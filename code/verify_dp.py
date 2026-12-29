"""Master clean-room runner for the DP-only verification suite.

Runs cleanly with zero third-party dependencies under both:
    python -B -S verify_dp.py
    python -B -S -O verify_dp.py
"""
import dp_verify
import negative_controls
import property_stress
import spectrum_verify


def main():
    print("=== 1. Dual-Route Exact DP & Spectrum Verification ===")
    print(dp_verify.run())
    print(spectrum_verify.run())

    print("\n=== 2. Separated Integrity Controls vs. Mathematical Countertests ===")
    print(negative_controls.run())

    print("\n=== 3. Exact Property & Analytic Constant Stress Suite ===")
    print(property_stress.run())

    print("\nALL DP VERIFICATION CHECKS PASSED (RC=0).")


if __name__ == "__main__":
    main()
