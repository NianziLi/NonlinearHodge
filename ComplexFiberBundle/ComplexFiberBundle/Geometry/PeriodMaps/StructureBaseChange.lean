import ComplexFiberBundle.Geometry.PeriodMaps.StructureGermPullback
import ComplexFiberBundle.Geometry.PeriodMaps.FrameBaseChange

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped ContDiff Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Submersion

namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

open MovingData LocalSheaf

open scoped TensorProduct

variable {X Y S T : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace S] [TopologicalSpace T]

variable {E F D Z : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F T]
    [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [ChartedSpace Z Y]
    {f : X → S} {h : Y → T} {e : Y → X} {g : T → S}
variable (q : PullSquare f h e g)
    (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f) (hh : ContMDiff 𝓘(ℂ,Z) 𝓘(ℂ,F) ⊤ h)
    (he : ContMDiff 𝓘(ℂ,Z) 𝓘(ℂ,D) ⊤ e) (hg : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ⊤ g)
variable [FiniteDimensional ℂ D] [FiniteDimensional ℂ Z]
    [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,Z) 1 Y]
variable [T2Space X] [T2Space Y] (hc : AnalyticCartesian F D Z f h e g)
variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    [IsManifold 𝓘(ℂ,E) 1 S] [IsManifold 𝓘(ℂ,F) 1 T]
    (sf : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
    (df : 1 = Module.finrank ℂ D - Module.finrank ℂ E)
    (pf : SmoothProjectiveCurves f)
    (sh : ∀ y, Function.Surjective (mfderiv 𝓘(ℂ,Z) 𝓘(ℂ,F) h y))
    (dh : 1 = Module.finrank ℂ Z - Module.finrank ℂ F)
    (ph : SmoothProjectiveCurves h)

include hc sf df pf sh dh ph

/-- A single finite family of stalk elements is a basis before pullback,
and its images under the given square are a basis over the new local ring.
The assertion about the new ring is proved on its own neighborhood. -/
theorem structurePullBasis (t : T) :
    ∃ (n : ℕ) (z : Fin n → oxGerm E D hf (g t)),
      Function.Bijective (fun a : Fin n → AnalyticStalk E (g t) => ∑ i, a i • z i) ∧
      Function.Bijective (fun b : Fin n → AnalyticStalk F t =>
        ∑ i, b i • pullStructureGerm q hf hh he hg t (z i)) := by
  obtain ⟨U,k,hk⟩ := holomorphic_submersion_atlas (V := Coord 1)
    (hf.mdifferentiable (by simp)) sf (by simpa [Coord] using df)
  obtain ⟨V,l,hl⟩ := holomorphic_submersion_atlas (V := Coord 1)
    (hh.mdifferentiable (by simp)) sh (by simpa [Coord] using dh)
  obtain ⟨W,n,a,ht,hb⟩ := holomorphic_frames k hk hf sf df pf (g t)
  let p := fun i : Fin n => imageCode hf (a i)
  let p' := fun i : Fin n => q.pullCode (PullSquare.ox D Z he) (p i)
  have hb' (r : T) (hr : r ∈ along g q.hg W) : Function.Bijective (frame l hl p' r) :=
    frame_pull_bijective q hf he k hk l hl hc p (t := r) hr (hb (g r) hr).1
  refine ⟨n,fun i => codeGerm hf ht (p i),(hb (g t) ht).2,?_⟩
  have ht' : t ∈ along g q.hg W := ht
  change Function.Bijective (germFrame hh ht' p')
  exact ⟨germFrame_injective l hl hh ht' (fun r hr => (hb' r hr).injective),
    germFrame_surjective l hl hh sh dh ph ht' (hb' t ht')⟩

/-- The canonical scalar extension of the pullback of the first direct
image of the structure sheaf is an isomorphism on every stalk. -/
theorem structureBaseChange (t : T) :
    letI : Algebra (AnalyticStalk E (g t)) (AnalyticStalk F t) :=
      (pullStalk E F g hg t).toAlgebra
    ∃! L : AnalyticStalk F t ⊗[AnalyticStalk E (g t)] oxGerm E D hf (g t)
        ≃ₗ[AnalyticStalk F t] oxGerm F Z hh t,
      ∀ (b : AnalyticStalk F t) (x : oxGerm E D hf (g t)),
        L (b ⊗ₜ[AnalyticStalk E (g t)] x) = b • pullStructureGerm q hf hh he hg t x := by
  let _ : Algebra (AnalyticStalk E (g t)) (AnalyticStalk F t) :=
    (pullStalk E F g hg t).toAlgebra
  obtain ⟨n,z,hz,hp⟩ := structurePullBasis q hf hh he hg hc sf df pf sh dh ph t
  let p : oxGerm E D hf (g t) →ₛₗ[algebraMap (AnalyticStalk E (g t)) (AnalyticStalk F t)]
      oxGerm F Z hh t := pullStructureGerm q hf hh he hg t
  refine ⟨frameBaseChange p z hz hp,frameBaseChange_tmul p z hz hp,?_⟩
  intro L hL
  apply LinearEquiv.ext
  intro u
  induction u using TensorProduct.inductionOn with
  | tmul b x => exact (hL b x).trans (frameBaseChange_tmul p z hz hp b x).symm
  | add x y hx hy => rw [map_add,map_add,hx,hy]

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
