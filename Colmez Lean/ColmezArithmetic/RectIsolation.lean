import ColmezArithmetic.RectAxis
import ColmezArithmetic.Polarization

/-!
# Integrality of a row and the denominator of a column

The image of a primitive axis under a trace row is supported at one
coordinate, so its entry is integral. For the reverse column we use the
relative different to separate that coordinate from the other extensions
of the same embedding. The argument also applies to the dual labels.
-/

noncomputable section
open Finset SharedLean.CM New.Colmez NumberField
open scoped Classical
namespace Colmez.Rect
variable {E B K L : Type} [Field E] [NumberField E] [Field B] [NumberField B]
    [Field K] [NumberField K] [Field L] [NumberField L] {n m : ℕ}
    {M : Submodule (𝓞 L) (Fin n → L)} {N : Submodule (𝓞 L) (Fin m → L)}

set_option maxHeartbeats 950000

theorem vector_action (τ : Fin n → B →ₐ[ℚ] K) (φ : K →ₐ[ℚ] L)
    (hM : CyclicFrame (fun i => φ.comp (τ i)) M)
    {x : (B →ₐ[ℚ] K) → 𝓞 K} (hx : x ∈ typeLattice integralLabel)
    {v : Fin n → L} (hv : v ∈ M) :
    (fun i => φ (x (τ i) : K) * v i) ∈ M := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨b,rfl⟩ := hu
    exact hM.stable b v hv
  | zero => simp; exact M.zero_mem
  | add u w _ _ hu hw =>
    convert M.add_mem hu hw using 1
    ext i
    simp [add_mul]
  | smul r u _ hu =>
    convert M.smul_mem (integralLabel φ r) hu using 1
    ext i
    simp [Algebra.smul_def,mul_assoc,integralLabel]

theorem row_integral {τ : Fin n → B →ₐ[ℚ] L} {σ : Fin m → E →ₐ[ℚ] L}
    (hM : CyclicFrame τ M) (hN : CyclicFrame σ N)
    {T : (Fin n → L) →ₗ[L] (Fin m → L)} (ht : ∀ v ∈ M, T v ∈ N)
    (i : Fin n) (j : Fin m)
    (h0 : ∀ k, j ≠ k → T (Pi.single i 1) k = 0) :
    T (Pi.single i 1) j ∈ (algebraMap (𝓞 L) L).range := by
  have eq : Pi.single j (T (Pi.single i 1) j) = T (Pi.single i 1) := by
    ext k
    by_cases h : j = k
    · subst k
      rw [Pi.single_eq_same]
    rw [Pi.single_eq_of_ne (Ne.symm h),h0 k h]
  rw [← hN.primitive,eq]
  exact ht _ ((hM.primitive _ _).mpr (Subring.one_mem _))

variable [IsGalois ℚ K] [Algebra E B]

theorem column_integral (a : E →ₐ[ℚ] B) (ha : ∀ x, a x = algebraMap E B x)
    (τ : Fin n → B →ₐ[ℚ] K) (hi : Function.Injective τ) (φ : K →ₐ[ℚ] L)
    (hM : CyclicFrame (fun i => φ.comp (τ i)) M) {v : Fin n → L} (hv : v ∈ M)
    (i : Fin n) (h0 : ∀ k, (τ k).comp a ≠ (τ i).comp a → v k = 0)
    {d : 𝓞 B} (hd : d ∈ differentIdeal (𝓞 E) (𝓞 B)) :
    φ (τ i (d : B)) * v i ∈ (algebraMap (𝓞 L) L).range := by
  have hm := Ideal.mem_map_of_mem (integralLabel (τ i)) hd
  rw [← relative_axis a ha (τ i)] at hm
  obtain ⟨x,hx,he,hz⟩ := hm
  have hvec := vector_action τ φ hM hx hv
  rw [← hM.primitive]
  convert hvec using 1
  ext k
  by_cases h : k = i
  · subst k
    rw [Pi.single_eq_same,he]
    rfl
  rw [Pi.single_eq_of_ne h]
  by_cases hres : (τ k).comp a = (τ i).comp a
  · rw [hz _ (mem_filter.mpr ⟨mem_erase.mpr ⟨mt (@hi k i) h,mem_univ _⟩,hres⟩)]
    simp
  rw [h0 k hres,mul_zero]

end Colmez.Rect
