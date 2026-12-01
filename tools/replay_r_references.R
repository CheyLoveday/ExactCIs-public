# Regenerate the retained R comparators independently of the ExactCIs runtime.
# Usage: Rscript --vanilla tools/replay_r_references.R tests/references

args <- commandArgs(trailingOnly = TRUE)
generate_wald <- identical(length(args), 2L) && args[[2]] == "--generate-wald"
if (length(args) != 1L && !generate_wald) stop("Pass a reference directory and optional --generate-wald")
versions <- c(exact2x2 = "1.6.8", PropCIs = "0.3.0")
for (pkg in names(versions)) {
  if (as.character(utils::packageVersion(pkg)) != versions[[pkg]]) {
    stop(sprintf("This replay requires %s %s", pkg, versions[[pkg]]))
  }
}

read_reference <- function(name, count) {
  fixture <- jsonlite::fromJSON(file.path(args[[1]], name), simplifyVector = FALSE)
  if (length(fixture$cases) != count || anyDuplicated(lapply(fixture$cases, `[[`, "table"))) {
    stop(sprintf("%s case selection changed", name))
  }
  fixture
}

read_table <- function(row) {
  cells <- vapply(row$table, identity, numeric(1))
  if (length(cells) != 4L || any(!is.finite(cells)) ||
      any(cells < 0 | cells != floor(cells))) stop("Invalid reference table")
  cells
}

matches <- function(actual, expected, absolute, relative = 0) {
  expected <- vapply(expected, as.double, numeric(1))
  if (length(actual) != length(expected) || anyNA(actual) || anyNA(expected)) {
    return(FALSE)
  }
  finite <- is.finite(expected)
  all(actual[!finite] == expected[!finite]) && all(is.finite(actual[finite])) &&
    all(abs(actual[finite] - expected[finite]) <=
        pmax(absolute, relative * abs(expected[finite])))
}

observe <- function(call) {
  warnings <- character()
  fit <- withCallingHandlers(call, warning = function(warning) {
    warnings <<- c(warnings, conditionMessage(warning))
    invokeRestart("muffleWarning")
  })
  list(fit = fit, warnings = as.list(warnings))
}

encode_interval <- function(interval) {
  lapply(as.numeric(interval), function(value) {
    if (identical(value, Inf)) "Infinity" else value
  })
}

ordered <- read_reference("exact2x2.json", 3L)
opt <- ordered$metadata$exact_options
if (!identical(opt$alternative, "two.sided") || !isTRUE(opt$conditional) ||
    opt$conf.level != 0.95 || opt$tol != 1e-9) stop("Ordered options changed")
ordered_results <- lapply(ordered$cases, function(row) {
  cells <- read_table(row)
  fits <- lapply(c("minlike", "blaker"), function(method) {
    observed <- observe(exact2x2::exact2x2(
      matrix(cells, nrow = 2, byrow = TRUE), or = row$theta,
      alternative = opt$alternative, tsmethod = method, conf.int = TRUE,
      conf.level = opt$conf.level, tol = opt$tol, conditional = opt$conditional,
      paired = FALSE, midp = FALSE, plot = FALSE
    ))
    fit <- observed$fit
    expected <- row[[method]]
    list(method = method, interval = encode_interval(fit$conf.int),
         p_value = unname(fit$p.value), warnings = observed$warnings,
         matches = matches(fit$conf.int, expected$interval, 2e-7, 2e-7) &&
           matches(fit$p.value, list(expected$p_value), 2e-12))
  })
  list(table = as.list(cells), theta = row$theta, methods = fits)
})

score <- read_reference("propcis_rr.json", 15L)
score_opt <- score$metadata$exact_options
if (score_opt$conf.level != 0.95 ||
    !identical(score_opt$continuity_correction, FALSE)) stop("Score options changed")
score_results <- lapply(score$cases, function(row) {
  cells <- read_table(row)
  observed <- observe(PropCIs::riskscoreci(
    x1 = cells[[1]], n1 = sum(cells[1:2]),
    x2 = cells[[3]], n2 = sum(cells[3:4]), conf.level = score_opt$conf.level
  ))
  interval <- observed$fit$conf.int
  agrees <- if (isTRUE(row$boundary)) {
    matches(interval, row$interval, 5e-10, 1e-4)
  } else {
    matches(interval, row$interval, 3e-8)
  }
  list(table = as.list(cells), interval = encode_interval(interval),
       warnings = observed$warnings, matches = agrees)
})

wald_options <- list(
  construction = "log-Wald", quantile = "stats::qnorm", alpha = 0.05,
  orientation = "a,b / c,d", correction = 0.5
)
wald_cases <- list(c(4, 4, 4, 4), c(12, 5, 8, 10), c(0, 5, 5, 10),
                   c(5, 15, 0, 10), c(0, 5, 0, 10), c(10, 0, 8, 0))
wald_reference <- function(cells, method) {
  odds <- method != "wald_rr"
  if (odds && (sum(cells[c(1L, 3L)]) == 0 || sum(cells[c(2L, 4L)]) == 0)) {
    return("NonIdentifiableError")
  }
  if (!odds && identical(unname(cells[c(1L, 3L)]), c(0, 0))) {
    return(list(0, "Infinity"))
  }
  corrected <- cells + if (method == "wald_haldane" || any(cells == 0)) 0.5 else 0
  if (odds) {
    log_estimate <- log(prod(corrected[c(1L, 4L)]) / prod(corrected[c(2L, 3L)]))
    variance <- sum(1 / corrected)
  } else {
    event <- corrected[c(1L, 3L)]
    total <- c(sum(corrected[1:2]), sum(corrected[3:4]))
    risk <- event / total
    log_estimate <- log(risk[[1]] / risk[[2]])
    variance <- sum((1 - risk) / event)
  }
  interval <- exp(log_estimate + c(-1, 1) * stats::qnorm(0.975) * sqrt(variance))
  if (!odds && cells[[1]] == 0) interval[[1]] <- 0
  if (!odds && cells[[3]] == 0) interval[[2]] <- Inf
  encode_interval(interval)
}
wald_methods <- c("wald", "wald_haldane", "wald_rr")
wald_results <- lapply(wald_cases, function(cells) {
  list(table = as.list(cells), intervals = setNames(
    lapply(wald_methods, function(method) wald_reference(cells, method)),
    wald_methods
  ))
})
if (generate_wald) {
  fixture <- list(metadata = list(
    source = R.version.string,
    generation = "Rscript --vanilla tools/replay_r_references.R tests/references --generate-wald",
    exact_options = wald_options
  ), cases = wald_results)
  cat(jsonlite::toJSON(fixture, auto_unbox = TRUE, pretty = TRUE, digits = NA),
      "\n", sep = "")
  quit(status = 0L)
}
wald <- read_reference("wald_r.json", length(wald_cases))
if (!identical(wald$metadata$exact_options, wald_options) ||
    !identical(lapply(wald$cases, read_table), wald_cases)) {
  stop("Wald reference options or case selection changed")
}
wald_passed <- all(vapply(seq_along(wald_results), function(i) {
  all(vapply(wald_methods, function(method) {
    observed <- wald_results[[i]]$intervals[[method]]
    expected <- wald$cases[[i]]$intervals[[method]]
    if (is.character(observed)) identical(observed, expected)
    else matches(vapply(observed, as.double, numeric(1)), expected, 0, 2e-13)
  }, logical(1)))
}, logical(1)))

passed <- all(vapply(ordered_results, function(row) {
  all(vapply(row$methods, function(fit) fit$matches, logical(1)))
}, logical(1))) && all(vapply(score_results, function(row) row$matches, logical(1))) &&
  wald_passed
output <- list(
  passed = passed, r = R.version.string, platform = R.version$platform,
  packages = as.list(c(versions, jsonlite = as.character(utils::packageVersion("jsonlite")))),
  ordered_options = c(opt, list(conf.int = TRUE, paired = FALSE, midp = FALSE, plot = FALSE)),
  score_options = score_opt,
  exact2x2 = ordered_results, PropCIs = score_results,
  wald_options = wald_options, wald = wald_results
)
cat(jsonlite::toJSON(output, auto_unbox = TRUE, pretty = TRUE, digits = NA), "\n", sep = "")
quit(status = if (passed) 0L else 1L)
