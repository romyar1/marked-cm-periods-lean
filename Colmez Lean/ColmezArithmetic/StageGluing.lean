import ColmezArithmetic.StageCharacter
import ColmezArithmetic.TerminalPairs
import ColmezArithmetic.StageTerminal

/-!
# The gluing identity on each marked stage

All signs and rank twists in the scalar are fixed by the auxiliary
character and the Gaussian generator of the stage. Only covariance
depends on the lift operators. Consequently the factor is independent
of the choice of pure tensor and of the source column.
-/
noncomputable section
open New New.Space New.IsSplitLevel NumberField SharedLean.CM Matrix
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Scales Terminal
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    [WeilData s.L] [Fact l.N.Prime] (ι : ℂ ≃+* PadicAlgCl l.N)

variable {X : ℕ → Type} [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
    (i : ∀ r, X r ⊕ Unit ≃ Rows x r) (g : ∀ r, Gf s.L (Rows x r))
    [Λ : IsSplitLevel (weightPlaces s.L ι) l.N]


def pairingScalar (X : ℕ → Type) [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)] (r : ℕ) : ℂ :=
  pairFactor ι (s.characters hx l hc).u (o a.Q x) (R x ^ 8) X
    (RankScalar.places l.N (s.branch hx l hc).z) r

theorem pairingScalar_norm (ha : ArchSize a.Q x) (r : ℕ) (hr : r < m x / 2) :
    ‖ι (s.pairingScalar hx l hc ι X r)‖ ≤ (l.N : ℝ) ^ (2 * s.f * b a.Q x) :=
  pairFactor_norm ι (s.characters hx l hc).u _ _ X _
    (fun _ hj => ha.terminal_weight hj) hr

def gluingScalar (X : ℕ → Type) [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)] : ℂ :=
  glueScalar l.N (m x / 2) s.f (fun j => Fintype.card (X (2*j+1) ⊕ Unit))
    (s.pairingScalar hx l hc ι X) (s.commutation hx l hc ι X)

include i in
theorem gluingScalar_norm (ha : ArchSize a.Q x) :
    ‖ι (s.gluingScalar hx l hc ι X)‖ ≤ (l.N : ℝ) ^ (m x * s.f * b a.Q x) := by
  have h := scalar_bound ι.toRingHom (m x / 2) s.f (b a.Q x)
    (fun j => Fintype.card (X (2*j+1) ⊕ Unit)) (s.pairingScalar hx l hc ι X)
    (s.commutation hx l hc ι X)
    (s.pairingScalar_norm (X := X) hx l hc ι ha) (fun r _ => s.commutation_norm hx l hc ι i r)
  rw [(half_edges hx).1] at h
  exact h

local notation "πₜ" => s.rowRep hx l ι i g
local notation "Pₜ" => weightPlaces s.L ι

abbrev EdgeLifts :=
  ∀ j : ℕ, (Matrix (X (j+1) ⊕ Unit) (X j ⊕ Unit) (LocProd Pₜ) → ℂ) →ₗ[ℂ]
    πₜ j →ₗ[ℂ] πₜ (j+1)

variable (L : s.EdgeLifts hx l ι i g)

def Covariance : Prop :=
  ∀ j < m x, Covariant (πₜ j) (πₜ (j+1)) (L j) (s.liftCharacter hx l hc (j+1))

def terminalEdges : s.EdgeLifts hx l ι i g :=
  fun j => if j < m x then L j else 0

local notation "Lₜ" => s.terminalEdges hx l ι i g L

theorem rowLaw (h : s.Covariance hx l hc ι i g L) (r : ℕ) :
    LiftLaw (πₜ r) (πₜ (r+1)) (Lₜ r) (s.commutation hx l hc ι X r) := by
  apply liftLaw_of_covariant _ _ _ _ (s.weight_unramified hx l hc ι (r+1))
  unfold terminalEdges
  split
  · exact h _ ‹_›
  · intro u v F _ φ
    simp

def gluedForms (φ : s.Source hx l hc) : πₜ (2 * (m x / 2)) :=
  compUpTo (M := fun r : ℕ => πₜ (2*r)) (gluedLift πₜ Lₜ
    (s.pairingScalar hx l hc ι X)) (m x / 2) φ.val

def directForms (φ : s.Source hx l hc) : πₜ (2 * (m x / 2)) :=
  compUpTo (fun r : ℕ => Lₜ r directDatum) (2 * (m x / 2))
    ((upOperator (πₜ 0) ^ (m x / 2)) φ.val)

set_option maxHeartbeats 1200000 in
theorem stage_glue (h : s.Covariance hx l hc ι i g L)
    {φ : s.Source hx l hc} (hφ : φ ∈ s.traceSource hx l hc (s.action hx l hc)) :
    s.gluedForms hx l hc ι i g L φ =
      s.gluingScalar hx l hc ι X • s.directForms hx l hc ι i g L φ := by
  have hr : φ.val ∈ ramified (πₜ 0) := s.trace_ramified hx l hc (i 0) (g 0) hφ
  have he := glued_eq πₜ (s.rowLaw hx l hc ι i g L h) hr
    (s.pairingScalar hx l hc ι X) (m x / 2)
  rw [weight_card ι l.terminal.stageSplit] at he
  exact he

set_option maxHeartbeats 1200000 in
def family_of_covariance (ha : ArchSize a.Q x) (h : s.Covariance hx l hc ι i g L)
    {φ : s.Source hx l hc} (hφ : φ ∈ s.traceSource hx l hc (s.action hx l hc))
    {J : Type} (ev : πₜ (2 * (m x / 2)) →ₗ[ℂ] (J → ℂ))
    (w : Terminal.ClassSum l.N (m x / 2) s.f (b a.Q x) (ι ∘ ev (s.directForms hx l hc ι i g L φ))) :
    DirectFamily l.N (m x / 2) s.f (b a.Q x) (ι ∘ ev (s.gluedForms hx l hc ι i g L φ)) :=
  family_of_direct πₜ ι.toRingHom ev _ (s.rowLaw hx l hc ι i g L h)
    (s.trace_ramified hx l hc (i 0) (g 0) hφ) (weight_card ι l.terminal.stageSplit)
    (s.pairingScalar_norm (X := X) hx l hc ι ha) (fun r _ => s.commutation_norm hx l hc ι i r) w

end Colmez.ChosenBottom.Stage
