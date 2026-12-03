"""Run every delivered exact verifier, with no solver dependencies."""
import verify
import kernel
import cyclic
import verify_holes
import verify_pattern
import verify_anchor

if __name__=='__main__':
    verify.finite_cases()
    verify.tail_cases()
    verify.uniform_checks()
    kernel.check()
    cyclic.check()
    verify_holes.check()
    verify_pattern.check()
    verify_anchor.check()
