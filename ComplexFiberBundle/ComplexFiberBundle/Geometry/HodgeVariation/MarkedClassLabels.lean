import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonReadGauge

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {G E R Z ι ν κ η : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup R] [NormedSpace ℝ R]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {S T P Q : Type*} [TopologicalSpace S] [TopologicalSpace T]
    [TopologicalSpace P] [TopologicalSpace Q]
    {H : Charts G Z η} {e : η}

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
  {A : Atlas P E S G ι} {B : Atlas Q R T G ν} {c : κ → OpenPartialHomeomorph T ℂ}

/-- The marked quotient label of a raw tensor pair. No representative
of the target gauge class is specified. Over the map a the target bundle
is the marked pullback in the second projection coordinates. -/
def Labels (a : S ≃ₜ T) (A : Atlas P E S G ι) (u : FixedTensor ι E Z)
    (x : stableClasses B c H e F) : Prop :=
  Quot.lift (fun v : Subtype (stablePair B c H e F) =>
      Isom.gauge A (markedPullbackAtlas a B) u v.val)
    (by
      intro v w h
      have hw : Isom.gauge (markedPullbackAtlas a B) (markedPullbackAtlas a B) v.val w.val :=
        (markedGauge a B _ _).mpr h
      exact propext ⟨fun h => h.trans hw,fun h => h.trans hw.symm⟩) x

variable {a : S ≃ₜ T} {u : FixedTensor ι E Z} {x y : stableClasses B c H e F}

theorem labels_mk (v : Subtype (stablePair B c H e F)) :
    Labels a A u (Quot.mk _ v : stableClasses B c H e F) ↔
      Isom.gauge A (markedPullbackAtlas a B) u v.val := Iff.rfl

/-- For any representative, the label means exactly that there is an
equivariant lift covering the marked map, intertwining both tensors in
both directions. -/
theorem labels_iff_lift (v : Subtype (stablePair B c H e F)) (hv : Quot.mk _ v = x) :
    Labels a A u x ↔ ∃ r : P ≃ₜ Q, (∀ p, B.π (r p) = a (A.π p)) ∧
      (∀ p g, r (A.R g p) = B.R g (r p)) ∧
      Isom.tensor A (markedPullbackAtlas a B) u v.val r ∧
      Isom.tensor (markedPullbackAtlas a B) A v.val u r.symm := by
  rw [← hv,labels_mk]
  constructor
  · rintro ⟨r,hp,hr,ht,hs⟩
    refine ⟨r,fun p => ?_,hr,ht,hs⟩
    exact (a.apply_symm_apply _).symm.trans (congrArg a (hp p))
  · rintro ⟨r,hp,hr,ht,hs⟩
    refine ⟨r,fun p => ?_,hr,ht,hs⟩
    exact (congrArg a.symm (hp p)).trans (a.symm_apply_apply _)

/-- The point is independent of the chosen lift and representative. -/
theorem Labels.unique (hx : Labels a A u x) (hy : Labels a A u y) : x = y := by
  obtain ⟨v,rfl⟩ := Quot.exists_rep x
  obtain ⟨w,rfl⟩ := Quot.exists_rep y
  rw [labels_mk] at hx hy
  exact Quot.sound ((markedGauge a B _ _).mp (hx.symm.trans hy))

theorem labels_iff_same
    (z : Subtype (stablePair A (markedCurveCharts a c) H e M)) :
    Labels a A z.val x ↔
      Isom.Same (Quot.mk _ z : stableClasses A (markedCurveCharts a c) H e M)
        (markedClassEquiv a B c H e F x) := by
  obtain ⟨v,rfl⟩ := Quot.exists_rep x
  exact (Isom.same_mk z ⟨v.val,(markedPair a B c H e F _).mpr v.property⟩).symm

/-- For the actual pullback model this is equality, in the quotient model’s own
quotient, with the image under the marked class equivalence. -/
theorem labels_iff_class
    (z : Subtype (stablePair (markedPullbackAtlas a B) (markedCurveCharts a c) H e F)) :
    Labels a (markedPullbackAtlas a B) z.val x ↔
      (Quot.mk _ z : stableClasses (markedPullbackAtlas a B) (markedCurveCharts a c) H e F) =
        markedClassEquiv a B c H e F x :=
  (labels_iff_same z).trans (Isom.same_eq _ _)

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
