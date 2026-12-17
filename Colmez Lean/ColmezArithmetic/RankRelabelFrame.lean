import ColmezArithmetic.RankFillingFrame
import ColmezArithmetic.RankReindexTest

/-!
# Pulling a filling frame back to the original row labels

The rational subgroup is detected by its rational matrix entries.
The same index equivalence transports every residue reduction and
preserves the real Haar measure.
-/
noncomputable section
open New New.Space NumberField Matrix
open scoped Classical
namespace Colmez.RankChain.Relabel

variable {E ι ι' : Type} [Field E] [CMType E] [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] (e : ι ≃ ι') {ε : ι → ℤˣ} (V : Space E ι ε)

theorem rational_iff (g : G E ε) :
    G.reindex e rfl g ∈ (V.reindex e rfl).Γ ↔ g ∈ V.Γ := by
  refine ⟨fun h ↦ V.mem_Gamma_iff_range.mpr fun i j ↦ ?_, rational e V⟩
  have hh := (V.reindex e rfl).mem_Gamma_iff_range.mp h (e i) (e j)
  change (V.reindex e rfl).ratCoordMatrix (G.reindex e rfl g) (e i) (e j) ∈ toAdele.range at hh
  rw [coord, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hh
  exact hh

def rationalEquiv : V.Γ ≃* (V.reindex e rfl).Γ where
  toFun g := ⟨G.reindex e rfl g.val, rational e V g.prop⟩
  invFun g := ⟨(G.reindex e rfl).symm g.val, (rational_iff e V _).mp (by
    rw [MulEquiv.apply_symm_apply]; exact g.prop)⟩
  left_inv g := Subtype.ext ((G.reindex e rfl).symm_apply_apply g.val)
  right_inv g := Subtype.ext ((G.reindex e rfl).apply_symm_apply g.val)
  map_mul' g h := Subtype.ext (map_mul _ _ _)

theorem integral_iff (g : Gf E ι) :
    finitePart e g ∈ stdLevel E ι' ↔ g ∈ stdLevel E ι := by
  refine ⟨fun h ↦ mem_stdLevel.mpr fun i j ↦ ?_, integral e⟩
  have hh := mem_stdLevel.mp h (e i) (e j)
  change g.val.val (e.symm (e i)) (e.symm (e j)) ∈ Ô E at hh
  simpa only [Equiv.symm_apply_apply] using hh

theorem components (γ : (V.reindex e rfl).Γ) :
    arch e ε ((rationalEquiv e V).symm γ).val.1 = γ.val.1 ∧
    finitePart e ((rationalEquiv e V).symm γ).val.2 = γ.val.2 := by
  have he := congrArg Subtype.val ((rationalEquiv e V).apply_symm_apply γ)
  let g := ((rationalEquiv e V).symm γ).val
  have hh : (arch e ε g.1,finitePart e g.2) = γ.val :=
    (adelic e g.1 g.2).symm.trans he
  exact ⟨congrArg Prod.fst hh,congrArg Prod.snd hh⟩

end Colmez.RankChain.Relabel

namespace Colmez.RankFilling
open RankChain.Relabel

variable {E ι : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
    {ε : ι → ℤˣ} {𝔰 : Shape} {S : Filling E 𝔰} (V : Space E ι ε) (e : ι ≃ 𝔰.BesselIndex)

set_option maxHeartbeats 850000 in
def originalFrame (H : Frame S (V.reindex e rfl) (Equiv.refl _)) : Frame S V e.symm where
  real := (arch e ε).trans H.real
  measure := H.measure.comp (arch_volume e ε)
  rat := H.rat.trans (rationalEquiv e V).symm
  finite := (finitePart e).trans H.finite
  shift := H.shift
  real_mul γ x := by
    have harch (g h : GInf E ε) : arch e ε (g * h) = arch e ε g * arch e ε h :=
      funext fun v ↦ map_mul (unitary e ε) (g v) (h v)
    change H.real (arch e ε (((rationalEquiv e V).symm (H.rat γ)).val.1 * x)) = _
    rw [harch, (components e V (H.rat γ)).1]
    exact H.real_mul γ (arch e ε x)
  finite_rat γ := by
    change H.shift * H.finite (finitePart e ((rationalEquiv e V).symm (H.rat γ)).val.2) *
      H.shift⁻¹ = _
    rw [(components e V (H.rat γ)).2]
    exact H.finite_rat γ
  integral g := (H.integral _).trans (integral_iff e g)
  reduces k := by
    funext p
    let k' : stdLevel E 𝔰.BesselIndex := ⟨finitePart e k.val, integral e k.prop⟩
    have h₀ : S.reduction ⟨H.finite k'.val, (H.integral k'.val).mpr k'.prop⟩ p.1 p.2 =
        stdLevel.reduceAt (place S p) k' := congrFun (H.reduces k') p
    exact congrArg (reindexGL e.symm) (h₀.trans (reduce e (place S p) k)) |>.trans
      ((reindexGL e).symm_apply_apply _)

end Colmez.RankFilling
