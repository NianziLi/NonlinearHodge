import NonlinearBKNMorphism.Algebra.LieTheory.SemisimpleAdjointCovering
import NonlinearBKNMorphism.Algebra.LieTheory.CentralCompactImaginaryReturn
import Mathlib.Algebra.Lie.Semisimple.Basic

noncomputable section

open NonlinearHodge.PaperGeometry
open NzLean.Algebra.SemisimpleAdjointCovering
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open scoped Manifold ContDiff

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

/-- It is enough to enclose the intrinsic derived series in a sequence of
submodules stable under taking the next bracket span. -/
private lemma vanishing_of_bracket_series {L : Type} [LieRing L] [LieAlgebra ℂ L]
    [LieAlgebra.IsSemisimple ℂ L] (W : Submodule ℂ L)
    (hW : ∀ x y : L, y ∈ W → ⁅x,y⁆ ∈ W)
    (V : ℕ → Submodule ℂ L) (h0 : V 0 = W)
    (hs : ∀ n, ∀ x ∈ V n, ∀ y ∈ V n, ⁅x,y⁆ ∈ V (n+1))
    (h : ∃ n, V n = ⊥) : W = ⊥ := by
  let I : LieIdeal ℂ L := { W with lie_mem := fun {x y} hy => hW x y hy }
  have hd (n : ℕ) : (LieAlgebra.derivedSeriesOfIdeal ℂ L n I : Submodule ℂ L) ≤ V n := by
    induction n with
    | zero =>
      rw [h0]
      exact le_refl W
    | succ n ih =>
      rw [LieAlgebra.derivedSeriesOfIdeal_succ]
      let J := LieAlgebra.derivedSeriesOfIdeal ℂ L n I
      refine le_trans (LieSubmodule.lieIdeal_oper_eq_linear_span' J J).le ?_
      apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,y,hy,rfl⟩
      exact hs n x (ih hx) y (ih hy)
  obtain ⟨n,hn⟩ := h
  have hz : LieAlgebra.derivedSeriesOfIdeal ℂ L n I = ⊥ := by
    apply eq_bot_iff.mpr
    exact (hd n).trans hn.le
  have hi : LieAlgebra.IsSolvable I :=
    LieAlgebra.IsSolvable.mk ((LieIdeal.derivedSeries_eq_bot_iff I n).mpr hz)
  exact congrArg (fun J : LieIdeal ℂ L => J.toSubmodule)
    (LieAlgebra.HasTrivialRadical.eq_bot_of_isSolvable I)

/-- Evaluating the differential of the adjoint representation at a
fixed vector computes the derivative of the conjugation labels. -/
theorem conjugationBracket_identity (S : ComplexManifold.{0}) [Group S.carrier]
    [LieGroup 𝓘(ℂ,S.model) ⊤ S.carrier] [ConnectedSpace S.carrier]
    [IsTopologicalGroup S.carrier] (h : SemisimpleAtIdentity S)
    (x y : GroupLieAlgebra 𝓘(ℂ,S.model) S.carrier) :
    groupBracket S.model S.carrier x y =
      (⁅x,y⁆ : GroupLieAlgebra 𝓘(ℂ,S.model) S.carrier) := by
  obtain ⟨F,B,hF,hB,hF',hd,_⟩ := adjointCovering S h
  let e : Op S.model →L[ℂ] S.model := ContinuousLinearMap.apply ℂ S.model (y : S.model)
  have he : MDifferentiableAt 𝓘(ℂ,Op S.model) 𝓘(ℂ,S.model) e (F 1) :=
    (e.contDiff (n := 1)).contDiffAt.contMDiffAt.mdifferentiableAt (by simp)
  have eq : (fun g : S.carrier => chartD S.model S.model (conjBy g) 1 y) = e ∘ F := by
    funext g
    rw [Function.comp_apply,hF]
    rfl
  have hc := mfderiv_comp (1 : S.carrier) he (hF' 1)
  rw [mfderiv_eq_fderiv,ContinuousLinearMap.fderiv,hd] at hc
  unfold groupBracket
  rw [eq]
  unfold chartD
  rw [hc]
  exact hB x y

/-- The semisimple factor in the reductive presentation has zero
solvable radical for the bracket defined by differentiating conjugation. -/
theorem identitySemisimpleBracket (S : ComplexManifold.{0}) [Group S.carrier]
    [LieGroup 𝓘(ℂ,S.model) ⊤ S.carrier] [ConnectedSpace S.carrier]
    [IsTopologicalGroup S.carrier] (h : SemisimpleAtIdentity S) :
    NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn.Semisimple S.model S.carrier := by
  let : LieGroup 𝓘(ℂ,S.model) ∞ S.carrier := inferInstance
  let : CompleteSpace S.model := FiniteDimensional.completeSpace ℂ _
  let : LieAlgebra.IsSemisimple ℂ (GroupLieAlgebra 𝓘(ℂ,S.model) S.carrier) := h
  intro W hW hz
  refine vanishing_of_bracket_series (L := GroupLieAlgebra 𝓘(ℂ,S.model) S.carrier)
    W ?_ (derivedSeries S.model S.carrier W) rfl ?_ hz
  · intro x y hy
    rw [← conjugationBracket_identity S h x y]
    exact hW x y hy
  · intro n x hx y hy
    rw [← conjugationBracket_identity S h x y]
    change groupBracket S.model S.carrier x y ∈
      derivedStep S.model S.carrier (derivedSeries S.model S.carrier W n)
    exact Submodule.subset_span ⟨x,hx,y,hy,rfl⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
