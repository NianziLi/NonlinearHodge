import ComplexFiberBundle.Geometry.HodgeVariation.CharacterChartOverlap
noncomputable section

open Filter
open scoped Topology ContDiff

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
universe u
variable {S : ComplexManifold.{u}} {D : HiggsMorphisms.Object S}
    {x : D.total.carrier}
    {M N W V : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup N] [NormedSpace ℝ N]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace CharacterChart

universe a b c
/-- A chart at each point of each open set, centered anew at the
given point of the total space. The dimensions and the ambient
marked base are allowed to depend on the patch. -/
structure Atlas (D : HiggsMorphisms.Object S) (ι : Type a)
    (P : ι → Type b) (Y : ι → Type c)
    [∀ i, NormedAddCommGroup (P i)] [∀ i, NormedSpace ℝ (P i)]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)] where
  domain : ι → Set D.total.carrier
  isOpen : ∀ i, IsOpen (domain i)
  cover : ∀ x, ∃ i, x ∈ domain i
  chart : ∀ i x, x ∈ domain i → CharacterChart D (P i) (Y i)
  overlap : ∀ i j x (hi : x ∈ domain i) (hj : x ∈ domain j),
    Nonempty ((chart i x hi).Change (chart j x hj))

namespace Atlas
variable {ι : Type a} {P : ι → Type b} {Y : ι → Type c}
    [∀ i, NormedAddCommGroup (P i)] [∀ i, NormedSpace ℝ (P i)]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)]
    (a : Atlas D ι P Y)

/-- Once the local calculation is made on the actual tangent, all
marking changes glue both lifts, both operators and the metric. -/
theorem descend
    (h : ∀ i x (hx : x ∈ a.domain i), ∃ s : NativeReconstruction D x,
      (a.chart i x hx).Reads s ∧ s.Laws) :
    ∃! r : ∀ x, NativeReconstruction D x,
      (∀ x, (r x).Laws) ∧ (∀ i x (hx : x ∈ a.domain i), (a.chart i x hx).Reads (r x)) := by
  choose k hk using a.cover
  choose r hr hl using fun x => h (k x) x (hk x)
  refine ⟨r,⟨hl,?_⟩,?_⟩
  · intro i x hx
    obtain ⟨c⟩ := a.overlap (k x) i x (hk x) hx
    exact c.read (hr x)
  · rintro q ⟨hq,hq'⟩
    funext x
    exact (hq' (k x) x (hk x)).unique (hr x) (hq x) (hl x)

end Atlas
end CharacterChart
end NonlinearHodge.PaperGeometry.SemisimpleEnergy
end