import ColmezArithmetic.RankOuterBlocks
import ColmezArithmetic.SeesawFlipScale

/-!
# The scales of the paired odd strings

On an interior pair the flip and two neighboring lattice exponents
leave the auxiliary ratio. At the last pair this ratio is precisely
the correction on the marked target row.
-/
noncomputable section
open New New.Seesaw New.Weil New.Space New.Grading New.Exchange NumberField Matrix SharedLean.CM
open scoped Classical Kronecker
namespace Colmez.ChosenBottom.Stage
open Scales RankChain RankFilling Colmez.Seesaw

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    [WeilData s.L]
    (i : Fin (m x/2))
local notation "a₀" => s.distinguishedRow hx (2*i.val)
local notation "b₀" => s.distinguishedRow hx (2*i.val+2)
local notation "H" => markedUnitary (s.row_split hx l hc) a₀ b₀
local notation "η" => (New.Weil.normNegOne (E := s.L) : 𝔸f s.L)
local notation "c₀" => planeValue (s.row_split hx l hc) a₀ b₀
local notation "Z" => Rows x (2*i.val) ⊕ Rows x (2*i.val+2)
local notation "e" => terminalIdem (s.factorHalf hx l hc)
local notation "u" => (s.latticeScale hx l hc (2*i.val))
local notation "v" => (s.latticeScale hx l hc (2*i.val+2))
local notation "f" => flipFactor s.L

omit [WeilData s.L] in
theorem row_ratio_off : ∀ w ∈ s.factorHalf hx l hc,
    w ∉ (s.characters hx l hc).𝔪.places ∧ star w ∉ (s.characters hx l hc).𝔪.places :=
  s.terminal_off l (s.branch hx l hc).z (s.branch hx l hc).aux
    (s.branch hx l hc).aux_norm (s.characters hx l hc).ideal

def pairFactor (k : Z) : 𝔸f s.L :=
  ((fun _ : Rows x (2*i.val) ↦ (f).val) ⊕ᵥ (1 : Rows x (2*i.val+2) → 𝔸f s.L)) k *
    outerScale (s.factorHalf hx l hc) (s.characters hx l hc).𝔪 (s.scaledRows hx i) k

theorem pairFactor_left (j : Rows x (2*i.val)) :
    s.pairFactor hx l hc i (.inl j) * (f)⁻¹.val = 1 := by
  simp [pairFactor,outerScale,rowMultiplier]

theorem pairFactor_right (j : Rows x (2*i.val+2)) (h : j ∉ s.scaledRows hx i) :
    s.pairFactor hx l hc i (.inr j) = 1 := by
  simp [pairFactor,outerScale,rowMultiplier,h]

set_option maxHeartbeats 800000 in
theorem pairFactor_last (h : ¬ 2*i.val+2 ≤ m x - 1) :
    s.pairFactor hx l hc i (.inr b₀) * (f)⁻¹.val = (u).val * (-η) := by
  have he : 2*i.val+2 = m x := by omega
  have hu : (f).val * (u).val = star η * auxRatio (s.characters hx l hc).𝔪 := by
    rw [latticeScale,show (m x - 1 - 2*i.val + 2)/2 = 1 by omega,pow_one]
    exact flipFactor_ratio _
  have hκ : s.pairFactor hx l hc i (.inr b₀) = auxRatio (s.characters hx l hc).𝔪 := by
    simp [pairFactor,outerScale,rowMultiplier,scaledRows,he,target_eq_ratio _ (s.row_ratio_off hx l hc)]
  rw [hκ,mul_comm]
  calc
    _ = (f)⁻¹.val * (star η * auxRatio (s.characters hx l hc).𝔪 * (-η)) := by
      rw [mul_right_comm (star η),mul_neg,star_normNegOne_mul_self,neg_neg,one_mul]
    _ = _ := by rw [← hu,← mul_assoc,← mul_assoc,Units.inv_mul,one_mul]

set_option maxHeartbeats 800000 in
theorem pairFactor_next (h : 2*i.val+2 ≤ m x - 1) :
    e * (f).val * (u).val = (v).val * (e * (star η * 1)) := by
  have hu : (u).val = (divStar (s.rowIdele hx l hc)).val * (v).val := by
    rw [latticeScale,latticeScale,
      show (m x - 1 - 2*i.val + 2)/2 = (m x - 1 - (2*i.val+2) + 2)/2 + 1 by omega,
      pow_succ']
    rfl
  have he : (f).val * (divStar (s.rowIdele hx l hc)).val =
      star η * auxRatio (s.characters hx l hc).𝔪 := flipFactor_ratio _
  rw [hu,mul_assoc,← mul_assoc (f).val,he,← mul_assoc,← mul_assoc,
    mul_right_comm e (star η),ratio_terminal _ (s.row_ratio_off hx l hc),mul_one,mul_comm _ (v).val]

omit [WeilData s.L] in
theorem rowPi_inv : algebraMap s.L (𝔸f s.L) ((s.branch hx l hc).z : s.L)⁻¹ =
    (s.rowPi hx l hc)⁻¹.val := by
  simp [rowPi,terminalIdele,← map_inv]

end Colmez.ChosenBottom.Stage
