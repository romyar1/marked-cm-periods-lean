import ColmezArithmetic.ExtensionBaseUnits
import ColmezArithmetic.ExtensionBaseOrbit

/-!
# Correcting a Lie generator by lifting units

The simultaneous local generator is an integral multiple of the chosen
generator in each projected ideal. These multiples are units modulo the
conductor. A common finite extension allows them to be replaced by units.
-/
noncomputable section
open NumberField Module New.Colmez
open scoped Classical Pointwise
namespace Colmez.Generator

variable {E L T ι : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    [Field T] [NumberField T] [Algebra L T] (e : ι → E →ₐ[ℚ] L)
    (M : Submodule (𝓞 L) (ι → L))

structure Projects (b : ι → L) : Prop where
  nz : ∀ i, b i ≠ 0
  attain : ∀ i, ∃ x ∈ M, x i = b i
  all : ∀ x ∈ M, ∀ i, ∃ r : 𝓞 L, x i = r • b i

theorem coprime {b : ι → L} (h : Projects M b) {d c : 𝓞 L} (hcop : IsCoprime d c)
    {m : ι → L} (hd : ∀ x ∈ M, d • x ∈ orbit (act e) m)
    {a : ι → 𝓞 L} (ha : ∀ i, m i = a i • b i) (i : ι) :
    IsCoprime (a i) c := by
  obtain ⟨x,hx,he⟩ := h.attain i
  obtain ⟨r,hr⟩ := coordinate e (hd x hx) i
  rw [Pi.smul_apply,he,ha,smul_smul,Algebra.smul_def,Algebra.smul_def] at hr
  have hmul : d = r * a i := RingOfIntegers.ext (mul_right_cancel₀ (h.nz i) hr)
  obtain ⟨p,q,hpq⟩ := hcop
  exact ⟨p*r,q,by rw [mul_assoc,← hmul,hpq]⟩

variable [Fintype ι] [DecidableEq ι]

omit [NumberField T] in
theorem from_axes (N : Submodule (𝓞 T) (ι → T)) (v : ι → T)
    (h : ∀ i, Pi.single i (v i) ∈ N) {x : ι → T}
    (hx : ∀ i, ∃ r : 𝓞 T, x i = r • v i) : x ∈ N := by
  choose r hr using hx
  have eq : x = ∑ i, r i • (Pi.single i (v i) : ι → T) := by
    ext i
    rw [Finset.sum_apply,Finset.sum_eq_single i]
    · rw [Pi.smul_apply,Pi.single_eq_same,hr]
    · intro j _ hj
      simp [Pi.single_eq_of_ne (Ne.symm hj)]
    · simp
  rw [eq]
  exact N.sum_mem fun i _ => N.smul_mem _ (h i)

omit [Fintype ι] in
theorem unit_axis {c : 𝓞 L} {i : ι}
    (hc : Pi.single i c ∈ typeLattice (fun j => integralLabel (e j)))
    (b : ι → T) (u : ι → 𝓞 T) (hu : IsUnit (u i)) :
    Pi.single i (algebraMap L T c * b i) ∈ orbit (act (label e T)) (fun j => u j • b j) := by
  let S := orbit (act (label e T)) (fun j => u j • b j)
  have h := axis e hc (fun j => u j • b j)
  have he : (Pi.single i (algebraMap L T c * (u i • b i)) : ι → T) =
      u i • (Pi.single i (algebraMap L T c * b i) : ι → T) := by
    ext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [Pi.single_eq_of_ne hj]
  rw [he] at h
  obtain ⟨r,hr⟩ := hu.exists_left_inv
  simpa only [← mul_smul,hr,one_smul] using S.smul_mem r h

end Colmez.Generator
