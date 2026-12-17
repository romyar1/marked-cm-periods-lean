import ColmezArithmetic.TerminalEntryEstimate
import ColmezArithmetic.LocalPathSpan

/-!
# Single-edge generators away from the terminal prime

A generator uses the product vacuum on every cell, translated by the
ordinary Heisenberg operator. Its central sign is a unit, so it can
be retained in the coefficient ring of the span.
-/
noncomputable section
open New New.Space New.stdLattice NumberField Matrix
open scoped Classical
namespace Colmez.Local
open Terminal Submodule
variable {E m n : Type} [Field E] [CMType E] [WeilData E] {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {d : 𝔸f E} {t : InfinitePlace E → ℂ} {c : ℂ}
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {κ : InfinitePlace E → ℕ → ℕ} {e ea eb : InfinitePlace E → ℤ}
    {a b : AutChar E} {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (hκ : IsLiftWeight n m κ eb e) (ha : a.HasWeight ea ψ) (hb : b.HasWeight eb ψ')
    (K : Subgroup (Gf E n)) (u : InfinitePlace E → ℂ)

local notation "V₀" => Space.hom (stdSpace E n) (stdSpace E m)

local notation "O" => ValuationSubring.toSubring (embValRing (p := p))

def shiftSeries (t : InfinitePlace E → ℂ) (c : ℂ) (x : m × n → 𝔸f E) :=
  (V₀).jetSeriesPi t ((V₀).ϱ (finVec x) (c ^ Fintype.card (m × n) • (V₀).vacElem))

def edgeValues (m n : Type) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (κ : InfinitePlace E → ℕ → ℕ) (p : ℕ) (d : 𝔸f E) (t : InfinitePlace E → ℂ) (c : ℂ) :
    Set ℂ := {z | ∃ x ∈ localPeriods (m × n) p d, ∃ i j, z = schurJet κ (shiftSeries t c x) i j}

set_option maxHeartbeats 850000 in
theorem schur_in_span {f : 𝒮 (V₀)}
    (hf : f ∈ shifts (p := p) V₀ (c ^ Fintype.card (m × n)) d)
    (i : WeylIndex m κ) (j : WeylIndex n κ) :
    schurJet κ ((V₀).jetSeriesPi t f) i j ∈ span O (edgeValues m n κ p d t c) := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨x,hx,rfl⟩ := hg
    have hu : ‖ιₚ (semichar x)‖ = 1 :=
      (ιₚ.toMonoidHom.isOfFinOrder (isOfFinOrder_semichar x)).norm_eq_one
    change schurJet κ ((V₀).jetSeriesPi t
      (semichar x • (V₀).ϱ (finVec x) (c ^ Fintype.card (m × n) • (V₀).vacElem))) i j ∈ _
    rw [map_smul,map_smul,Matrix.smul_apply]
    exact smul_mem _ (⟨semichar x,hu.le⟩ : O) (subset_span ⟨x,hx,i,j,rfl⟩)
  | zero => simp
  | add _ _ _ _ hg hg' =>
    rw [map_add,map_add,Matrix.add_apply]
    exact add_mem hg hg'
  | smul z g _ hg =>
    change schurJet κ ((V₀).jetSeriesPi t ((z : ℂ) • g)) i j ∈ _
    rw [map_smul,map_smul,Matrix.smul_apply]
    exact smul_mem _ z hg

local notation "T₀" => thetaKernel hκ t ha hb K

set_option maxHeartbeats 1050000 in
theorem entry_in_span (hd : d ∈ Ô E)
    {x : m × n → 𝔸f E} (hx : x ∈ localPeriods (m × n) p d)
    {v : (V₀).finitePart}
    (hv : v.val = (V₀).finHeisenbergOp x (c ^ Fintype.card (m × n) • (V₀).vacElem))
    {g : Gf E n} {g' : Gf E m} (hg : g ∈ integralAbove n p) (hg' : g' ∈ integralAbove m p)
    (j : WeylIndex n κ) (i : WeylIndex m κ) :
    (T₀).jetMap ((T₀).ω (g,g') v) (Pi.single j 1) i ∈ span O (edgeValues m n κ p d t c) := by
  let F := pairWeil (stdSpace E n) (stdSpace E m) a b ((1,g),1,g') v.val
  have hF : F ∈ shifts (p := p) V₀ (c ^ Fintype.card (m × n)) d := by
    unfold F
    rw [hv]
    exact pair_shift _ ha hb hg hg' hd hx
  change (schurJet κ ((V₀).jetSeriesPi t F) *ᵥ Pi.single j 1) i ∈ _
  rw [mulVec_single_one]
  exact schur_in_span hF i j

end Colmez.Local
