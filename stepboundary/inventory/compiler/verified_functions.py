"""Yield successful function records that were selected for verification."""


def verified_functions(profile):
    for module in profile["times-ms"]["smt"]["smt-run-module-times"]:
        for function in module["function-breakdown"]:
            # --verify-function reports unselected functions as successful zero-time records.
            if function.get("success") and function.get("time-micros", 0) > 0:
                yield function
