import ColmezArithmetic.RectLinks
import ColmezArithmetic.RectMorphism
import ColmezArithmetic.RectBlocks
import ColmezArithmetic.RectLocal

/-!
# The archimedean formula for two coherently paired models

Compare each lift with the dual lift on the conjugate complex fibre.
The initial maps need not be isogenies. Surjectivity on the quotient
side is supplied by the support of the trace row in tangent coordinates.
-/
noncomputable section
open New New.Arakelov New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open SharedLean.CM ERH.Colmez Matrix
open ERH.VacuumDescent.CubicalFibreModel
open scoped Classical Matrix
namespace Colmez.Rect
attribute [local instance 2000] New.instModuleObjInt
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 330000

variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
    {C C' : HodgeChart K n} {D D' : HodgeChart K m} {σ₀ : K →+* ℂ}
    {P : Frame C σ₀} {P' : Frame C' σ₀} {Q : Frame D σ₀} {Q' : Frame D' σ₀}
    {f : Matrix (Fin m) (Fin n) ℂ}

theorem adjoint_linear (f : Matrix (Fin m) (Fin n) ℂ) (w : Fin m → ℂ) (z : Fin n → ℂ) :
    hodgePeriodPairing (Fin n) (linear fᴴ w) z =
      hodgePeriodPairing (Fin m) w (linear f z) := by
  have h := PeriodSummand.hodge_adjoint (Matrix.toLin' f) w z
  rw [periodAdjoint,LinearMap.toMatrix'_toLin'] at h
  exact h

theorem norm_at (hP : Family P P') (hQ : Family Q Q')
    (l : Lift P Q (linear f)) (l' : Lift Q' P' (linear fᴴ))
    (σ : K →+* ℂ) (i : Fin n) (j : Fin m)
    (hsurj : ∀ F, Reads σ (C.t σ) (D.t σ) l.tangent F → Function.Surjective F) :
    ‖C.t σ i‖ * ‖C'.t σ i‖ * ‖σ (l'.tangent (Pi.single j 1) i)‖ =
    ‖D.t σ j‖ * ‖D'.t σ j‖ * ‖σ (l.tangent (Pi.single i 1) j)‖ := by
  obtain ⟨s,hs⟩ := New.exists_ringEquiv_extend rfl σ₀ σ σ₀.injective σ.injective
  obtain ⟨I,hI,N,hN,hn,hP⟩ := hP
  obtain ⟨_,_,_,_,hm,hQ⟩ := hQ
  obtain ⟨R,R',jA,jA',hjA,hjA',ca,ca',⟨PA⟩⟩ := hP σ s hs
  obtain ⟨S,S',jB,jB',hjB,_,cb,cb',⟨PB⟩⟩ := hQ σ s hs
  obtain ⟨J,hJ,M,hM,hp⟩ := CMExponential.projective_complex P'.X
  obtain ⟨g,F,hg,hF,rF⟩ := l.at_embedding R S
  obtain ⟨g',G,hg',hG,rG⟩ := l'.at_embedding S' R'
  have adj := rectangular_adjoint (N₀ := N) (MA' := M) s hjA hjB hjA' PA PB
    hN hn hn hM hp hm l.g l'.g (linear f) (linear fᴴ) l.point l'.point (adjoint_linear f)
    g (baseChangeHom_factor Q.cart ca cb l.square hg)
    g' (baseChangeHom_factor P'.cart cb' ca' l'.square hg')
    F G hF hG (hsurj F rF)
  exact norm_entry F G adj i j (rF.entry i j) (rG.entry j i)

theorem part_formula (hP : Family P P') (hQ : Family Q Q')
    (l : Lift P Q (linear f)) (l' : Lift Q' P' (linear fᴴ))
    {r : Fin n → Fin m} (hr : Function.Surjective r)
    {x x' : Fin n → K} (hn : ∀ i, x i ≠ 0) (hn' : ∀ i, x' i ≠ 0)
    {U : (Fin m → K) →ₗ[K] (Fin n → K)} {T : (Fin n → K) →ₗ[K] (Fin m → K)}
    (h : Block r x l.tangent U) (h' : Block r x' T l'.tangent) (i : Fin n) :
    2 * (C.part C' i - D.part D' (r i)) =
      (Real.log (absNorm (l.tangent (Pi.single i 1) (r i))) -
        Real.log (absNorm (l'.tangent (Pi.single (r i) 1) i))) / Module.finrank ℚ K :=
  part_change C.t C'.t D.t D'.t i (r i) _ _
    (left_ne_zero_of_mul ((h.product i).symm ▸ hn i))
    (right_ne_zero_of_mul ((h'.product i).symm ▸ hn' i))
    (fun σ => C.regular σ i) (fun σ => C'.regular σ i)
    (fun σ => D.regular σ (r i)) (fun σ => D'.regular σ (r i))
    (fun σ => norm_at hP hQ l l' σ i (r i) (fun _ hF => h.surjective hn hr hF))

end Colmez.Rect
