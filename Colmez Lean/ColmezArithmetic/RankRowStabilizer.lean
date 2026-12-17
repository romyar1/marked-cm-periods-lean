import ColmezArithmetic.RankTerminalIdele
import Lib.General.LinearAlgebra.TensorChains

/-!
# A terminal row condition over the residue fields

Adapted from Axiom Math, `New/Spanning/Unfolding/FillingAdmissible.lean`,
lines 691–750, revision c578e9b1, under Apache 2.0. See
`third_party/erh-totally-real`. We work over an arbitrary CM field
with a split prime and a chosen norm generator.
-/

noncomputable section
open New New.Space NumberField Matrix MulAction
open scoped Classical

namespace Colmez.RankFilling
variable {κ : Type} [Fintype κ] [DecidableEq κ] (k₀ : κ)

def rowGroup (K : Type) [Field K] : Subgroup (GL κ K) :=
  (stabilizer (GL κ K) (Pi.single k₀ 1 : κ → K)).comap invTransposeGL.toMonoidHom

theorem rowGroup_index (K : Type) [Field K] [Finite K] :
    (rowGroup k₀ K).index = Nat.card K ^ Fintype.card κ - 1 := by
  have hne : (Pi.single k₀ 1 : κ → K) ≠ 0 := by
    intro h
    simpa using congrFun h k₀
  rw [rowGroup, Subgroup.index_comap_of_surjective _ invTransposeGL.surjective,
    index_stabilizer_GL_vector hne]

theorem mem_rowGroup {K : Type} [Field K] (M : GL κ K) :
    M ∈ rowGroup k₀ K ↔ ∀ j : κ, M.val k₀ j = if j = k₀ then 1 else 0 := by
  have h_inv : (invTransposeGL M)⁻¹ = transposeGL M :=
    Units.ext (by simp [invTransposeGL, transposeGL])
  rw [rowGroup, Subgroup.mem_comap, MulAction.mem_stabilizer_iff, MulEquiv.coe_toMonoidHom,
    show (invTransposeGL M • (Pi.single k₀ 1 : κ → K) = Pi.single k₀ 1) ↔
      (invTransposeGL M)⁻¹ • (Pi.single k₀ 1 : κ → K) = Pi.single k₀ 1 by
      rw [inv_smul_eq_iff, eq_comm],
    h_inv, Units.smul_def, Matrix.smul_eq_mulVec,
    show (transposeGL M).1 = M.1.transpose from rfl, funext_iff]
  refine forall_congr' fun j ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply, eq_comm]

open RankScalar
variable {E : Type} [Field E] [CMType E] {p : ℕ} {z : 𝓞 E}
  (hp : p.Prime) (hs : SplitsCompletely E p) (hz : z * star z = p)

include hp hs hz

theorem terminal_row (x : Gf E κ) (hx : x.1 ∈ intGL κ (Ô E)) :
    (∀ (_ : Unit) (j : κ), (x.1.1 - 1) k₀ j ∈ Ô E ∙ (terminalIdele hp hz).val) ↔
      ∀ w : ↥(places p z), stdLevel.reduceFamily Subtype.val ⟨x, hx⟩ w ∈
        rowGroup k₀ (ResField w.val) := by
  let r (j : κ) : Ô E := ⟨x.1.1 k₀ j, hx.isIntMatrix k₀ j⟩ - if j = k₀ then 1 else 0
  have hval (j : κ) : (r j : 𝔸f E) = (x.1.1 - 1) k₀ j := by
    by_cases hj : j = k₀
    · subst hj
      simp only [r, ↓reduceIte, Matrix.sub_apply, Matrix.one_apply_eq]
      rfl
    · simp only [r, hj, ↓reduceIte, Matrix.sub_apply, Matrix.one_apply_ne (Ne.symm hj)]
      rfl
  have hmem (j : κ) : (x.1.1 - 1) k₀ j ∈ Ô E ∙ (terminalIdele hp hz).val ↔
      algebraMap (𝓞 E) (Ô E) z ∣ r j := by
    rw [← hval j, Submodule.mem_span_singleton, dvd_def]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a, Subtype.ext ?_⟩
      change (r j : 𝔸f E) = (algebraMap (𝓞 E) (Ô E) z : 𝔸f E) * a.1
      rw [mul_comm]
      exact ha.symm
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_⟩
      have h₁ : (r j : 𝔸f E) = (algebraMap (𝓞 E) (Ô E) z : 𝔸f E) * a.1 :=
        congrArg Subtype.val ha
      rw [mul_comm] at h₁
      exact h₁.symm
  have hfix (w : ↥(places p z)) :
      stdLevel.reduceFamily Subtype.val ⟨x, hx⟩ w ∈ rowGroup k₀ (ResField w.val) ↔
      ∀ j : κ, reduceAt w.1 (r j) = 0 := by
    rw [mem_rowGroup]
    refine forall_congr' fun j ↦ ?_
    change reduceAt w.1 ⟨x.1.1 k₀ j, hx.isIntMatrix k₀ j⟩ = (if j = k₀ then 1 else 0) ↔ _
    by_cases hj : j = k₀
    · simp only [hj, ↓reduceIte, r, map_sub, map_one, sub_eq_zero]
    · simp only [hj, ↓reduceIte, r, sub_zero]
  have hv {w : FinPlace E} (hw : z ∈ w.asIdeal) : w.intValuation z = WithZero.exp (-1) :=
    hs.intValuation_eq_of_mul_star (hz ▸ w.asIdeal.mul_mem_right (star z) hw)
      (a := z) (c := 1) (by simpa using hz) p.coprime_one_right hw
  simp only [hmem, dvd_iff_reduceAt_eq_zero hv, hfix, forall_const, ← places_iff hp hz]
  exact ⟨fun h w j ↦ h j w.1 w.2, fun h j w hw ↦ h ⟨w, hw⟩ j⟩

end Colmez.RankFilling
