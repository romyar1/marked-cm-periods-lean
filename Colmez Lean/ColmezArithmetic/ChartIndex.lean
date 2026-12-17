import ColmezArithmetic.TypeIndex
import Lib.CM.Colmez.CyclicLatticeIndex

/-!
# Discriminant of a locally cyclic Lie lattice over a field of definition

The field L of a good model and of its integral tangent generators may
be much larger than the Galois splitting field K of the CM type.
-/
noncomputable section
open Finset NumberField SharedLean.CM New.Colmez Module
open scoped Classical Pointwise
namespace Colmez
variable {E K L ι : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Field L] [NumberField L] [Fintype ι] [DecidableEq ι]
    {τ : ι → E →ₐ[ℚ] K}

omit [Fintype ι] [DecidableEq ι] in
theorem label_comp_injective (hτ : Function.Injective τ) (φ : K →ₐ[ℚ] L) :
    Function.Injective (fun i => φ.comp (τ i)) := by
  intro i j h
  exact hτ (AlgHom.ext fun x => φ.injective (AlgHom.congr_fun h x))

theorem family_extension (τ : ι → E →ₐ[ℚ] K) (φ : K →ₐ[ℚ] L) (i : ι) :
    eigenProd (fun j => integralLabel (φ.comp (τ j))) i =
      Ideal.map (integralLabel φ) (eigenProd (fun j => integralLabel (τ j)) i) := by
  change _ = Ideal.mapHom (integralLabel φ) _
  rw [eigenProd, eigenProd, map_prod]
  refine prod_congr rfl fun j _ => ?_
  rw [Ideal.mapHom_apply, diffIdeal, diffIdeal, Ideal.map_span, ← Set.range_comp]
  apply congrArg Ideal.span
  apply congrArg Set.range
  funext a
  rw [Function.comp_apply, map_sub]
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem log_norm_extended (φ : K →ₐ[ℚ] L) (I : Ideal (𝓞 K)) :
    Real.log ((Ideal.map (integralLabel φ) I).absNorm : ℝ) / finrank ℚ L =
      Real.log (I.absNorm : ℝ) / finrank ℚ K := by
  let _ := φ.toAlgebra
  change Real.log ((Ideal.map (algebraMap (𝓞 K) (𝓞 L)) I).absNorm : ℝ) / _ = _
  rw [Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L,
    Nat.cast_pow, Real.log_pow, ← finrank_mul_finrank ℚ K L, Nat.cast_mul]
  have hd : (finrank K L : ℝ) ≠ 0 := by exact_mod_cast (finrank_pos (R := K) (M := L)).ne'
  field_simp

/-- The two module conditions on the integral Lie lattice concern its
action modulo maximal ideals and the primitive coordinate vectors. -/
structure CyclicFrame (e : ι → E →ₐ[ℚ] L) (M : Submodule (𝓞 L) (ι → L)) : Prop where
  stable : ∀ (a : 𝓞 E) (x : ι → L), x ∈ M → (fun i => e i a * x i) ∈ M
  cyclic : ∀ P : Ideal (𝓞 L), P.IsMaximal → ∃ m ∈ M,
    M ≤ Submodule.span (𝓞 L) (Set.range fun a : 𝓞 E => fun i => e i a * m i) ⊔ P • M
  primitive : ∀ (i : ι) (y : L), Pi.single i y ∈ M ↔ y ∈ (algebraMap (𝓞 L) L).range

variable [IsGalois ℚ K]

theorem frame_index (hτ : Function.Injective τ) (φ : K →ₐ[ℚ] L)
    (hm : IsLocallyMonogenic (fun i => integralLabel (φ.comp (τ i))))
    {M : Submodule (𝓞 L) (ι → L)} (hfg : M.FG)
    (hf : CyclicFrame (fun i => φ.comp (τ i)) M) :
    (2 : ℂ) * ((Real.log ((coordLattice (𝓞 L) L ι).toAddSubgroup.relIndex
      M.toAddSubgroup : ℝ) / finrank ℚ L : ℝ) : ℂ) =
      Fintype.card ι * (Real.log (rootDiscr E) : ℂ) -
        conductor K (total (Set.range τ)) := by
  have hi := family_injective (label_comp_injective hτ φ)
  have he := relIndex_coordLattice_sq_of_cyclic (O := 𝓞 L) (K := L)
    RingOfIntegers.coe_injective _ hi hm M hfg hf.stable hf.cyclic hf.primitive
  have ha := congrArg (fun n : ℕ => ((Real.log n / finrank ℚ L : ℝ) : ℂ)) he
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_prod, Real.log_prod (fun i _ =>
    Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp (eigenProd_ne_bot hi i))),
    sum_div, Complex.ofReal_sum] at ha
  simp only [family_extension, log_norm_extended, family_norm hτ, sum_sub_distrib, sum_const,
    card_univ, nsmul_eq_mul] at ha
  rw [total_enum hτ rfl, map_sum]
  simpa only [Nat.cast_ofNat, mul_div_assoc, Complex.ofReal_mul, Complex.ofReal_ofNat] using ha

end Colmez
