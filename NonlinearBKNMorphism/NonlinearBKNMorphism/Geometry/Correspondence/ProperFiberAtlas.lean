import NonlinearBKNMorphism.Cohomology.Transgression.CanonicalEnergies

/-!
# Finite relative charts above a point of a proper submersion

Compactness is needed only on the central level set. Shrinking the
patches there also gives compact support for the weights, even over
a noncompact base. Properness lets the same patches cover every
fiber over a smaller base neighborhood.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open MeasureTheory Set Coupling.Global
open scoped Manifold ContDiff

variable {B W T S : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    [TopologicalSpace T] [ChartedSpace (B × W) T] [IsManifold 𝓘(ℂ,B × W) 1 T]
    [T2Space T] [SecondCountableTopology T]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S] [T2Space S]
    [MeasurableSpace B] [BorelSpace B] [MeasurableSpace W] [BorelSpace W]
    [MeasurableSpace T] [BorelSpace T] {f : T → S}
    {O : Subfibrations.TwoForm (B × W) T} {k : ℕ}

local instance properRealSource : IsManifold 𝓘(ℝ,B × W) ∞ T := Graphs.realBaseSmooth (B × W) T
local instance properRealBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance properRankB : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance properRankW : FiniteDimensional ℝ W := Module.Finite.trans (R := ℝ) ℂ W

local notation "E₀" => B × W
local notation "I₀" => 𝓘(ℝ,B × W)

variable (G : MetricTensor (B × W) T) (b : Module.Basis (Fin (Module.finrank ℝ B)) ℝ B)
    (e : Module.Basis (Fin (2*k)) ℝ W) (hp : IsProperMap f)

include hp in
theorem SubmersionAtlas.of_fiber (s : S) (c : FiberCoordinates B W f s) :
    ∃ q : OpenPartialHomeomorph S B, s ∈ q.source ∧
      ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ q q.source ∧
      ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ q.symm q.target ∧
      (q : S → B) = chartAt B s ∧ (q.symm : B → S) = (chartAt B s).symm ∧
      ∃ A : SubmersionAtlas (G.volume (b.prod e) 0) b.addHaar e.addHaar f q,
        ∀ j x, x ∈ (A.patch j).chart.source → f x ∈ (chartAt B s).source := by
  classical
  let _ : LocallyCompactSpace T := ChartedSpace.locallyCompactSpace (B × W) T
  let _ : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace B S
  let Z := {y : T // f y = s}
  let a := chartAt B s
  choose V hV hm hV' hVc using fun y : Z =>
    exists_open_between_and_isCompact_closure (isCompact_singleton (x := y.val))
      (c.c y).open_source (singleton_subset_iff.mpr (c.mem y))
  obtain ⟨t,ht⟩ := (hp.isCompact_preimage (isCompact_singleton (x := s))).elim_finite_subcover
    V hV (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hm _ (mem_singleton _)⟩)
  let d := Fintype.equivFin (↥t)
  let i (j) := (d.symm j).val
  let L := ⋃ j, V (i j)
  have openL : IsOpen L := isOpen_iUnion (fun _ => hV _)
  have sub : f ⁻¹' {s} ⊆ L := by
    intro x hx
    obtain ⟨y,hy,h⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_iUnion.mpr ⟨d ⟨y,hy⟩,by simpa [i] using h⟩
  have ho := a.open_source.inter (hp.isClosedMap _ openL.isClosed_compl).isOpen_compl
  have hs : s ∈ a.source ∩ (f '' Lᶜ)ᶜ := by
    refine ⟨mem_chart_source _ _,?_⟩
    rintro ⟨x,hx,h⟩
    exact hx (sub h)
  obtain ⟨U,hU,hsU,hu,_⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := s)) ho (singleton_subset_iff.mpr hs)
  have cover : f ⁻¹' closure U ⊆ L := by
    intro x hx
    by_contra h
    exact (hu hx).2 ⟨x,h,rfl⟩
  obtain ⟨w,hw⟩ := SmoothPartitionOfUnity.exists_isSubordinate I₀
    (isClosed_closure.preimage hp.continuous : IsClosed (f ⁻¹' closure U))
    (fun j => V (i j)) (fun _ => hV _) cover
  have inv (j) : Nonempty (DensityChart.InverseDensity (G.volume (b.prod e) 0)
      (b.addHaar.prod e.addHaar) (c.c (i j))) := by
    rw [← Module.Basis.prod_addHaar]
    exact ⟨G.chartInverseDensity (b.prod e) 0 _ (c.forward (i j)) (c.inverse (i j))⟩
  let J (j) := Classical.choice (inv j)
  refine ⟨a.restrOpen U hU,⟨hs.1,hsU (mem_singleton _)⟩,
    contMDiffOn_chart.mono (fun _ h => h.1),contMDiffOn_chart_symm.mono (fun _ h => h.1),
    rfl,rfl,{
      count := Fintype.card (↥t)
      patch := fun j => (J j).toDensityChart
      forward := fun j => c.forward (i j)
      inverse := fun j => c.inverse (i j)
      jac := fun j => (J j).regular.congr (fun _ hx => indicator_of_mem hx _)
      projects := fun j => c.projects (i j)
      reads := ?_
      weight := fun j => w j
      smooth := fun j => (w j).contMDiff
      support := fun j => (hw j).trans (subset_closure.trans (hV' _))
      compact := fun j => (hVc (i j)).of_isClosed_subset (isClosed_tsupport _)
        ((hw j).trans subset_closure)
      nonneg := w.nonneg
      partition := fun x hx => w.sum_finsupport' _
        (show x ∈ f ⁻¹' closure U from subset_closure hx.2) (Finset.subset_univ _) },fun j => c.maps (i j)⟩
  intro j x hx hy
  have hy' : a.symm ((c.c (i j) x).1) ∈ U := hy.2
  rw [c.projects (i j) x hx, a.left_inv (c.maps (i j) x hx)] at hy'
  exact ⟨c.maps (i j) x hx,hy'⟩

include G hp in
theorem FiberAtlas.of_proper (h : ∀ s, FiberCoordinates B W f s)
    (hf : ContMDiff I₀ 𝓘(ℝ,B) ∞ f)
    (hO : Subfibrations.SmoothTwo O)
    (hv : ∀ x (L : W →L[ℝ] E₀), Function.Injective L →
      (∀ v, D E₀ B f x (L v) = 0) → exteriorPower k (val O x) (L ∘ e) ≠ 0) :
    Nonempty (FiberAtlas f e O) := by
  let b := Module.finBasis ℝ B
  choose q hm hfwd hrev _ _ A _ using fun s => SubmersionAtlas.of_fiber G b e hp s (h s)
  exact ⟨{
    μ := G.volume (b.prod e) 0
    τ := b.addHaar
    q := q
    mem := hm
    forward := hfwd
    inverse := hrev
    atlas := A
    orients := fun s => (A s).orients_of_vertical e hf hO hv (hrev s) }⟩

end NonlinearBKNMorphism.Bochner
