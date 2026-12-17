import ColmezArithmetic.TerminalEdgeLevel
import ColmezArithmetic.TerminalProjection
import ColmezArithmetic.TerminalReindex

/-!
# Direct insertion commutes with the two integrated levels

The two actions preserve the distinguished last column in adapted
coordinates. The common character factor of the change of bases
does not have to be evaluated.
-/
noncomputable section
open New New.Space New.IsSplitLevel New.Exchange New.Seesaw New.Gf
open Matrix GeneralLinearGroup NumberField
open scoped Classical
namespace Colmez.Terminal

variable {E R T n m : Type} [Field E] [CMType E] [WeilData E]
    [Fintype R] [Fintype T] [DecidableEq R] [DecidableEq T]
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {P S : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime]
    [Λ : IsSplitLevel P N] [hS : IsSplitLevel S N]
    (i : n ⊕ Unit ≃ R) (k : m ⊕ Unit ≃ T) (a b : AutChar E)
    {K : Subgroup (Gf E R)} {K' : Subgroup (Gf E T)}
    (hK : ∀ u ∈ K, u ∈ stdLevel E R ∧ MarkedRow S (i (.inr ())) u)
    (hK' : ∀ v ∈ K', v ∈ stdLevel E T ∧ MarkedRow S (k (.inr ())) v)
    (u : K) (v : K') (d : ((stdSpace E R).hom (stdSpace E T)).finitePart)

local notation "g₀" => basis (P := P) i S
local notation "g₁" => basis (P := P) k S
local notation "Ω" => pairWeilFinite (stdSpace E R) (stdSpace E T) a b

omit [WeilData E] hS in
theorem project_local (w : Gf E R) :
    reindexGL i (project (P := P) i g₀ w) =
      (reindexGL i (Λ.diagN n S))⁻¹ * atPlaces P w * reindexGL i (Λ.diagN n S) := by
  simp [project, basis]

include hS hK hK' in
set_option maxHeartbeats 1250000 in
theorem direct_action :
    Ω (u.val,v.val) (Ω (g₀,g₁) (Λ.edgeOp (relabel i k directDatum) d)) =
      Ω (g₀,g₁) (Λ.edgeOp (relabel i k directDatum) (Ω (u.val,v.val) d)) := by
  have hu := project_mem (P := P) i hK u
  have hv := project_mem (P := P) k hK' v
  have hi : (fun M : Matrix (m ⊕ Unit) (n ⊕ Unit) (LocProd P) => Λ.directDatum ((project (P := P) k g₁ v.val)⁻¹.val * M *
        (project (P := P) i g₀ u.val).val)) = Λ.directDatum :=
    funext (directDatum_mul_mul_of_mem_mirabolic hu hv)
  have he := relabel_action i k Λ.directDatum (project (P := P) i g₀ u.val)
    (project (P := P) k g₁ v.val)
  rw [hi, project_local, project_local] at he
  unfold directDatum lastColDatum at he ⊢
  rw [relabel_integral] at he ⊢
  exact based_edge a b _ _ _ (hK _ u.prop).1 (hK' _ v.prop).1 (congrFun he.symm) d

end Colmez.Terminal
