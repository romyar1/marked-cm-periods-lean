import ColmezArithmetic.SeparationLiftTensor
import ColmezArithmetic.SeparationAuxSum

/-!
# The iterated upper lift at the marked stage

The terminal point is the block diagonal embedding of the argument
with last entry one. The class tuple supplies all preceding points.
Only the first m kernel entries are used.
-/

noncomputable section
open New New.Space New.Kernel NumberField SharedLean.CM Real Matrix Finset
open scoped Classical Matrix
namespace Colmez.ChosenBottom.Stage
open Scales
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (d : s.LevelsData l) (b₀ : s.Branch hx l)
    [WeilData s.L] {𝔪 : Modulus s.L} (u : Auxiliary 𝔪 (m x))
    (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ₀ : B.L →+* ℂ) (c : ℕ → ℂ)

abbrev InitialForm :=
  AlgForm (Rows x 0) (s.diagram hx).input ((s.diagram hx).sourceTwist 0)

abbrev Displacements := ∀ r, Cells x r → 𝔸f s.L

abbrev External (Z : Type) :=
  Z × Arch.Gluing (Rows x) (InfinitePlace s.L) (s.diagram hx).m l.N

abbrev Tuples := Arch.ClassTuple (Rows x) d.L (s.diagram hx).m

def vacua (δ : s.Displacements) (r : ℕ) : (s.arrowSpace r).finitePart :=
  s.vacuumDatum (c r) (δ r)

def embedLast : s.Points →* Gf s.L (Rows x (s.diagram hx).m) :=
  (U.block (R := 𝔸f s.L) (s.lastRow hx)).comp
    (MonoidHom.inl (U 1) (U (1 : Matrix Unit Unit (𝔸f s.L))))

def terminalPoints (p : s.Points) : ∀ i, Gf s.L (Rows x i) :=
  Pi.mulSingle (s.diagram hx).m (s.embedLast hx p)

def classPoints (p : s.Points) (q : s.Tuples hx l d) :=
  LiftSum.points (K := d.L) q (s.terminalPoints hx p)

def classRoute (δ : s.Displacements) (p : s.Points) (q : s.Tuples hx l d) : s.Route :=
  ⟨δ, s.classPoints hx l d p q, fun i => s.classPoints hx l d p q (i+1)⟩

def branchLinear :
    (s.Input hx (s.diagram hx).m → ℂ) →ₗ[ℂ] (s.Output hx → ℂ) :=
  (s.diagram hx).scalar (fun i => Φ i (b₀.restrictionFactor : s.L)) •
    Matrix.toLin' (b₀.B.map (Int.cast : ℤ → ℂ))

omit [WeilData s.L] in
theorem branchLinear_apply (ξ : s.Input hx (s.diagram hx).m → ℂ) :
    s.branchLinear hx l b₀ ξ = s.term hx l b₀ (RingHom.id ℂ) ξ := rfl

/-- The zero extension beyond the last edge lets the tensor-chain
indexing run through all natural numbers. -/
def upperKernels (r : ℕ) :
    Kernel (Rows x r) (Rows x (r + 1)) (s.diagram hx).input ((s.diagram hx).sourceTwist r)
      ((s.diagram hx).sourceTwist (r + 1)) (d.L r) (s.arrowSpace r).finitePart :=
  if hr : r < m x then s.upperKernel hx l d b₀ u r hr (s.direction M B g σ₀)
  else
    { ω := Representation.trivial ℂ _ _
      jetMap := 0
      equivariant := by intros; simp
      isOpen_stabilizer := by intro v; simp [rightStabilizer, Representation.trivial]; exact isOpen_univ }

set_option maxHeartbeats 700000 in
theorem path_iterate (δ : s.Displacements) (φ : s.InitialForm hx)
    (p : s.Points) (q : s.Tuples hx l d) {r : ℕ} (hr : r ≤ m x) :
    LiftSum.path (s.upperKernels hx l d b₀ u M B g σ₀) (s.vacua c δ) φ
      (s.classPoints hx l d p q) r =
    s.iterate hx l d b₀ u M B g σ₀ c (s.classRoute hx l d δ p q)
      (φ.val (s.classPoints hx l d p q 0)) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have h := ih (Nat.le_of_succ_le hr)
    unfold LiftSum.path at h ⊢
    have hr' : r < m x := hr
    rw [compUpTo_succ_apply, h, iterate, dite_eq_left hr', upperKernels, dite_eq_left hr']
    rfl

end Colmez.ChosenBottom.Stage
