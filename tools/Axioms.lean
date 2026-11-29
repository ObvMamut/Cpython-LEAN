/-
Prints the axioms of the main theorems, for tools/check.sh. Every name listed here must
depend only on propext, Classical.choice and Quot.sound (docs/PROOF.md#trust-base).
Add each new main theorem here when it is proven.
-/
import Uscale

open Uscale

#print axioms scale_correct_print
#print axioms scale_correct_parse
#print axioms pmNat_eq
#print axioms pm_lt_two_pow_128
#print axioms checkAll_print
#print axioms checkAll_parse
#print axioms modfirst_correct
#print axioms dtoa_mode0_correct_of_short
#print axioms rnd64_eq_some_iff
#print axioms rnd64_convex
#print axioms isShortest_unique
#print axioms log10_pow2_eq
#print axioms log2_pow10_eq
#print axioms skewed_eq
#print axioms pe_eq_log2_pow10
#print axioms unpack64_correct
#print axioms fixed_correct_q
#print axioms exact_path_correct
#print axioms decimal_exponent_eq
#print axioms exact_calls_fit
#print axioms dtoa_mode2_correct_q
#print axioms dtoa_mode3_correct_q
#print axioms short_q_correct
#print axioms short_q_unpack_correct
#print axioms uscale_correct
#print axioms uscale_correct_small
#print axioms uscale_correct_of_shiftOk
#print axioms fixed_shiftOk
#print axioms short_shiftOk_normal
#print axioms short_shiftOk_skewed
#print axioms short_shiftOk_subnormal
#print axioms pmHi_lt
#print axioms pow10_entry_eq
#print axioms packShift_range
#print axioms short_digits_eq
#print axioms short_correct
#print axioms fixed_width_eq
#print axioms fixed_correct
#print axioms dtoa_mode0_correct
#print axioms dtoa_mode2_correct
#print axioms dtoa_mode3_correct
#print axioms dtoa_mode3_fast_correct
#print axioms mode3_fast_exact_fits
#print axioms mode0_ref_spec
#print axioms mode0Spec_iff
#print axioms mode0_ref_at_le
#print axioms mode2_ref_spec
#print axioms mode2Spec_iff
#print axioms mode3_ref_spec
#print axioms mode3Spec_iff
#print axioms isShortest_ndigits_le
#print axioms short_digits_lt
#print axioms dtoa_mode0_digits_length
#print axioms dtoa_mode2_digits_length
#print axioms dtoa_mode3_digits_length
#print axioms roundAt_digits_lt
#print axioms dtoa_decpt_lt
#print axioms digit_string_eq
#print axioms digit_string_length_le
#print axioms rotr64_eq
#print axioms trim_test
#print axioms trim_step_word_eq
#print axioms trim_zeros_word_eq
#print axioms mul64_split
#print axioms mul64_split_words
#print axioms CoreModel.unpack_eq_ourUnpacked
#print axioms CoreModel.coreValue_unpack
#print axioms CoreModel.model_ofScientific_eq_rnd64
#print axioms CoreModel.float_ofScientific_eq_rnd64
#print axioms CoreModel.isShortest_model_ofScientific
#print axioms CoreModel.roundsTo_div_num_den
#print axioms CoreModel.model_mul_roundsTo
#print axioms uscale_correct_parse
#print axioms uscale_correct_parse_of_range
#print axioms parse_digits_correct
#print axioms parse_trunc_correct
