import ColmezArithmetic.TerminalSchrodinger

/-!
# A level action on a datum written in adapted coordinates

This is the integral change of variables in Axiom Math,
New/UpperBound/Divisibility/ValuationAtLevel.lean, lines 766–806,
revision c578e9b1, Apache 2.0. The two bases and the residue
function are arbitrary. We isolate the matrix identity as a premise.
-/
noncomputable section
open New New.Space New.IsSplitLevel New.Exchange New.Seesaw New.Gf
open Matrix GeneralLinearGroup NumberField
open scoped Classical
namespace Colmez.Terminal

variable {E R T : Type} [Field E] [CMType E] [WeilData E]
    [Fintype R] [Fintype T] [DecidableEq R] [DecidableEq T]
    {P : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime] [Λ : IsSplitLevel P N]
    (a b : AutChar E) (g : GL R (LocProd P)) (h : GL T (LocProd P))
    (f : Matrix T R (P → ZMod N) → ℂ)
    {u : Gf E R} {v : Gf E T} (hu : u ∈ stdLevel E R) (hv : v ∈ stdLevel E T)
    (hf : ∀ M, Λ.liftFn f ((h⁻¹ * atPlaces P v * h)⁻¹.val * M * (g⁻¹ * atPlaces P u * g).val) =
      Λ.liftFn f M)
    (d : ((stdSpace E R).hom (stdSpace E T)).finitePart)

local notation "Ω" => pairWeilFinite (stdSpace E R) (stdSpace E T) a b

include hu hv hf in
set_option maxHeartbeats 1000000 in
theorem integral_edge :
    Ω (u,v) (Λ.edgeOp (fun M => Λ.liftFn f (h⁻¹.val * M * g.val)) d) =
      Λ.edgeOp (fun M => Λ.liftFn f (h⁻¹.val * M * g.val)) (Ω (u,v) d) := by
  ext1
  simp [edgeOp, -coe_units_inv, -val_map_apply]
  dsimp only [Function.comp_def]
  rw [pairWeil_schrodingerOp_of_mem Λ.terminalDisjoint
    (hΨ := Λ.terminal_schwartz_mul g f h) hu hv]
  refine congrArg (Space.schrodingerOp _ _ · _) (funext fun x => ?_)
  have hleft : (v.1.1)⁻¹.map (evalPlaces P) = (atPlaces P v).1⁻¹ := by
    rw [← coe_units_inv (atPlaces _ _), ← map_inv, ← coe_units_inv v.1]
    rfl
  have hright : u.1.1.map (evalPlaces P) = (atPlaces P u).1 := rfl
  refine Eq.trans ?_ (hf (h⁻¹.val * (vecToMatrix x).map (evalPlaces P) * g.val))
  simp [hleft, hright, Matrix.mul_assoc, -val_map_apply]

include hu hv hf in
set_option maxHeartbeats 950000 in
theorem based_edge :
    Ω (u,v) (Ω (Λ.terminalEmbed g, Λ.terminalEmbed h) (Λ.edgeOp (Λ.liftFn f) d)) =
      Ω (Λ.terminalEmbed g, Λ.terminalEmbed h) (Λ.edgeOp (Λ.liftFn f) (Ω (u,v) d)) := by
  simp only [pairWeilFinite_edgeOp,Units.smul_def,map_smul,integral_edge a b g h f hu hv hf]

end Colmez.Terminal
