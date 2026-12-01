# Regenerate the retained R comparators independently of the ExactCIs runtime.
# Usage: Rscript --vanilla tools/replay_r_references.R tests/references

args <- commandArgs(trailingOnly = TRUE)
if (length(args) != 1L) stop("Pass the directory of frozen reference JSON files")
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

passed <- all(vapply(ordered_results, function(row) {
  all(vapply(row$methods, function(fit) fit$matches, logical(1)))
}, logical(1))) && all(vapply(score_results, function(row) row$matches, logical(1)))
output <- list(
  passed = passed, r = R.version.string, platform = R.version$platform,
  packages = as.list(c(versions, jsonlite = as.character(utils::packageVersion("jsonlite")))),
  ordered_options = c(opt, list(conf.int = TRUE, paired = FALSE, midp = FALSE, plot = FALSE)),
  score_options = score_opt,
  exact2x2 = ordered_results, PropCIs = score_results
)
cat(jsonlite::toJSON(output, auto_unbox = TRUE, pretty = TRUE, digits = NA), "\n", sep = "")
quit(status = if (passed) 0L else 1L)
