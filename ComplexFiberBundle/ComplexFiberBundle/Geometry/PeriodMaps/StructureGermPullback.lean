import ComplexFiberBundle.Geometry.PeriodMaps.AnalyticFiberPullback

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

theorem pullStructure_has {t : T} {x : oxGerm E D hf (g t)} {u : X → X → ℂ}
    (hx : x.Has u) :
    oxGerm.Has (hf := hh) (s := t) (q.pullGerm (PullSquare.ox D Z he) t x)
      (fun y z => u (e y) (e z)) := by
  obtain ⟨W,hW,p,rfl,rfl⟩ := hx
  exact ⟨along g q.hg W,hW,q.pullCode (PullSquare.ox D Z he) p,rfl,rfl⟩

/-- The pullback of the direct-image stalk, semilinear over the actual
homomorphism of holomorphic local rings. -/
def pullStructureGerm (t : T) :
    oxGerm E D hf (g t) →ₛₗ[pullStalk E F g hg t] oxGerm F Z hh t where
  toFun := q.pullGerm (PullSquare.ox D Z he) t
  map_add' x y := by
    obtain ⟨u,hu⟩ := oxGerm.has x
    obtain ⟨v,hv⟩ := oxGerm.has y
    exact (pullStructure_has q hf hh he (hu.add hv)).eq
      ((pullStructure_has q hf hh he hu).add (pullStructure_has q hf hh he hv)) rfl
  map_smul' m x := by
    obtain ⟨u,hu⟩ := oxGerm.has x
    obtain ⟨a,ha⟩ := oxGerm.scalar m
    refine (pullStructure_has q hf hh he (hu.smul ha)).eq
      ((pullStructure_has q hf hh he hu).smul (pullStalk_repr E F g hg t m a ha)) ?_
    funext y z
    change a (f (e z)) * u (e y) (e z) = a (g (h z)) * u (e y) (e z)
    rw [q.comm]

theorem pullStructureGerm_apply (t : T) (x : oxGerm E D hf (g t)) :
    pullStructureGerm q hf hh he hg t x = q.pullGerm (PullSquare.ox D Z he) t x := rfl

theorem pullStructureGerm_code {t : T} {W : Opens S} (ht : g t ∈ W)
    (p : Code (oxCoeff D X) (preOpen hf.continuous W)) :
    pullStructureGerm q hf hh he hg t (codeGerm hf ht p) =
      codeGerm hh (show t ∈ along g q.hg W from ht) (q.pullCode (PullSquare.ox D Z he) p) := rfl

variable {U : CoverDolbeault.OpenCover X X} {V : CoverDolbeault.OpenCover Y Y}
    (k : AdaptedFrames.Atlas (E := D) (B := E) f U (Coord 1))
    (hk : k.InverseHolomorphic)
    (l : AdaptedFrames.Atlas (E := Z) (B := F) h V (Coord 1))
    (hl : l.InverseHolomorphic)
variable [FiniteDimensional ℂ D] [FiniteDimensional ℂ Z]
    [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,Z) 1 Y]
variable [T2Space X] [T2Space Y] (hc : AnalyticCartesian F D Z f h e g)

/-- Evaluation on the new fiber agrees with first evaluating the original
stalk and then pulling back the resulting cohomology class. -/
theorem pullStructureGerm_restrict (t : T) (x : oxGerm E D hf (g t)) :
    letI : ChartedSpace (Coord 1) (CurveFiber f (g t)) := k.fiberChartedSpace (g t)
    letI : ChartedSpace (Coord 1) (CurveFiber h t) := l.fiberChartedSpace t
    fiberRestriction hh (incl l hl t) (pullStructureGerm q hf hh he hg t x) =
      fiberPullEquiv k hk l hl q he hc t (fiberRestriction hf (incl k hk (g t)) x) := by
  obtain ⟨_,W,hW,p,rfl,rfl⟩ := oxGerm.has x
  rfl

variable {I : Type} [Fintype I] {W : Opens S}
    (p : I → Code (oxCoeff D X) (preOpen hf.continuous W))

/-- On each fiber, the matrix of generators of the pulled-back classes
is obtained by applying the fiber cohomology equivalence. -/
theorem frame_pull {t : T} (ht : g t ∈ W) (a : I → ℂ) :
    letI : ChartedSpace (Coord 1) (CurveFiber f (g t)) := k.fiberChartedSpace (g t)
    letI : ChartedSpace (Coord 1) (CurveFiber h t) := l.fiberChartedSpace t
    frame l hl (fun i => q.pullCode (PullSquare.ox D Z he) (p i)) t a =
      fiberPullEquiv k hk l hl q he hc t (frame k hk p (g t) a) := by
  let _ : ChartedSpace (Coord 1) (CurveFiber f (g t)) := k.fiberChartedSpace (g t)
  let _ : ChartedSpace (Coord 1) (CurveFiber h t) := l.fiberChartedSpace t
  let p' := fun i : I => q.pullCode (PullSquare.ox D Z he) (p i)
  have hm : ∀ z : CurveFiber f (g t), z.val ∈ preOpen hf.continuous W :=
    image_in_preOpen hf (fun z : CurveFiber f (g t) => z.property) ht
  have hn : ∀ z : CurveFiber h t, z.val ∈ preOpen q.hh (along g q.hg W) := by
    intro z
    change g (h z.val) ∈ W
    rw [z.property]
    exact ht
  change (∑ i, a i • cls _ (restriction l hl t (p' i))) =
    fiberPullEquiv k hk l hl q he hc t (∑ i, a i • cls _ (restriction k hk (g t) (p i)))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  simp only [restriction, dite_eq_left hm, dite_eq_left hn]
  rfl

include hc in
theorem frame_pull_bijective {t : T} (ht : g t ∈ W)
    (hb : Function.Bijective (frame k hk p (g t))) :
    Function.Bijective (frame l hl (fun i => q.pullCode (PullSquare.ox D Z he) (p i)) t) := by
  let _ : ChartedSpace (Coord 1) (CurveFiber f (g t)) := k.fiberChartedSpace (g t)
  let _ : ChartedSpace (Coord 1) (CurveFiber h t) := l.fiberChartedSpace t
  have eq : ⇑(frame l hl (fun i => q.pullCode (PullSquare.ox D Z he) (p i)) t) =
      fiberPullEquiv k hk l hl q he hc t ∘ frame k hk p (g t) :=
    funext (frame_pull q hf he k hk l hl hc p ht)
  rw [eq]
  exact (fiberPullEquiv k hk l hl q he hc t).bijective.comp hb

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
