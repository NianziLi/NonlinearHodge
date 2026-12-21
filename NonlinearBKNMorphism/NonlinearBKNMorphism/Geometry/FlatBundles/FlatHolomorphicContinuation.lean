import NonlinearBKNMorphism.Geometry.FlatBundles.FlatHorizontalAtlas

/-! # Holomorphic continuation in a flat product atlas -/

noncomputable section
open Set Topology
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.FlatCharts

universe u
variable {ι B : Type u} [TopologicalSpace B] (Y : ComplexManifold.{u})
  (Z : FiberBundleCore ι B Y.carrier) (flat : Flat Z)

local notation "P" => horizontalCore Z flat
local notation "cov" => horizontal_isCoveringMap Z flat

/-- The lift of a path by continuation of an arbitrary initial fiber value. -/
def continued {s t : B} (γ : Path s t) (y : Y.carrier) :
    C(unitInterval,(P).TotalSpace) :=
  (cov).liftPath γ.toContinuousMap ⟨s, Plaque.mk y⟩ γ.source

theorem continued_base {s t : B} (γ : Path s t) (y : Y.carrier) (v : unitInterval) :
    (continued Y Z flat γ y v).1 = γ v :=
  congrFun ((cov).liftPath_lifts γ.toContinuousMap ⟨s, Plaque.mk y⟩ γ.source) v

def continuedValue {s t : B} (γ : Path s t) (v : unitInterval) (y : Y.carrier) : Y.carrier :=
  (continued Y Z flat γ y v).2.point

theorem continuedValue_zero {s t : B} (γ : Path s t) (y : Y.carrier) :
    continuedValue Y Z flat γ 0 y = y :=
  congrArg (fun x : (P).TotalSpace => x.2.point)
    ((cov).liftPath_zero γ.toContinuousMap ⟨s, Plaque.mk y⟩ γ.source)

/-- On a path segment contained in one flat chart, continuation has a
single constant horizontal fiber coordinate. -/
theorem continued_chart_constant {s t : B} (γ : Path s t) (i : ι)
    {v w : unitInterval} (h : v ≤ w) (patch : Icc v w ⊆ γ ⁻¹' Z.baseSet i) (y : Y.carrier) :
    Z.coordChange (Z.indexAt (γ v)) i (γ v) (continuedValue Y Z flat γ v y) =
    Z.coordChange (Z.indexAt (γ w)) i (γ w) (continuedValue Y Z flat γ w y) := by
  let l := continued Y Z flat γ y
  let e := (P).localTriv i
  let d (a : unitInterval) := (e (l a)).2
  have cont : ContinuousOn d (Icc v w) := by
    apply (e.continuousOn_toFun.comp l.continuous.continuousOn ?_).snd
    intro z hz
    apply e.mem_source.2
    change (l z).1 ∈ Z.baseSet i
    rw [continued_base]
    exact patch hz
  have seg : IsPreconnected (Icc v w) := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [Set.image_subtype_val_Icc]
    exact isPreconnected_Icc
  have he : d v = d w := (seg.image d cont).subsingleton
    ⟨v, ⟨le_rfl, h⟩, rfl⟩ ⟨w, ⟨h, le_rfl⟩, rfl⟩
  have hval := congrArg Plaque.point he
  change Z.coordChange (Z.indexAt (l v).1) i (l v).1 (continuedValue Y Z flat γ v y) =
    Z.coordChange (Z.indexAt (l w).1) i (l w).1 (continuedValue Y Z flat γ w y) at hval
  simpa only [l, continued_base] using hval

theorem continued_segment {s t : B} (γ : Path s t) (i : ι)
    {v w : unitInterval} (h : v ≤ w) (patch : Icc v w ⊆ γ ⁻¹' Z.baseSet i) (y : Y.carrier) :
    continuedValue Y Z flat γ w y = Z.coordChange i (Z.indexAt (γ w)) (γ w)
      (Z.coordChange (Z.indexAt (γ v)) i (γ v) (continuedValue Y Z flat γ v y)) := by
  rw [continued_chart_constant Y Z flat γ i h patch y]
  rw [Z.coordChange_comp, Z.coordChange_self]
  · exact Z.mem_baseSet_at _
  · exact ⟨⟨Z.mem_baseSet_at _, patch ⟨h,le_rfl⟩⟩,Z.mem_baseSet_at _⟩

/-- Holomorphicity of every transition between product charts in the
original fibers. -/
def FiberHolomorphic : Prop := ∀ i j (s : B), s ∈ Z.baseSet i ∩ Z.baseSet j →
  MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) (Z.coordChange i j s)

/-- Parallel transport across a path is holomorphic in the initial value.
A finite subdivision, chosen for the base path alone, works for every
initial fiber point simultaneously. -/
theorem continuedValue_holomorphic (hol : FiberHolomorphic Y Z) {s t : B} (γ : Path s t) :
    MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) (continuedValue Y Z flat γ 1) := by
  obtain ⟨v, hv0, mono, ⟨N, hN⟩, each⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun i => (Z.isOpen_baseSet i).preimage γ.continuous)
      (fun t _ => Set.mem_iUnion.2 ⟨Z.indexAt (γ t), Z.mem_baseSet_at _⟩)
  have inductionStep (n : ℕ) :
      MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) (continuedValue Y Z flat γ (v n)) := by
    induction n with
    | zero =>
      rw [hv0, show continuedValue Y Z flat γ 0 = id from funext (continuedValue_zero Y Z flat γ)]
      exact mdifferentiable_id
    | succ n prev =>
      obtain ⟨i, patch⟩ := each n
      have h := mono n.le_succ
      have left := hol (Z.indexAt (γ (v n))) i _ ⟨Z.mem_baseSet_at _, patch ⟨le_rfl,h⟩⟩
      have right := hol i (Z.indexAt (γ (v (n+1)))) _ ⟨patch ⟨h,le_rfl⟩, Z.mem_baseSet_at _⟩
      convert right.comp (left.comp prev) using 1
      exact funext (continued_segment Y Z flat γ i h patch)
  simpa only [hN N le_rfl] using inductionStep N

end NonlinearHodge.PaperGeometry.FlatCharts
