import ComplexFiberBundle.Geometry.PeriodMaps.CurveSigns
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Geometry.Manifold.IsManifold.Basic
namespace ComplexFiberBundle.Geometry.PeriodMaps.SingularPath

noncomputable section

open scoped Topology
open Filter

universe u v w
variable {X : Type u} [TopologicalSpace X]
variable {m : ℕ}


open scoped Manifold ContDiff

variable [ChartedSpace ℂ X]

/-- Transitions on a smooth complex curve are holomorphic on their source. -/
theorem holomorphic_curve_transitions [IsManifold 𝓘(ℂ, ℂ) ∞ X] (x y : X) :
    DifferentiableOn ℂ ((chartAt ℂ x).symm.trans (chartAt ℂ y))
      ((chartAt ℂ x).symm.trans (chartAt ℂ y)).source := by
  have h := IsManifold.compatible_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) (n := ∞) x)
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) (n := ∞) y)
  let T := (chartAt ℂ x).symm.trans (chartAt ℂ y)
  have ht : ContDiffOn ℂ ∞ T T.source := by
    have h' : ContDiffOn ℂ ∞ T (T.source ∩ Set.range (id : ℂ → ℂ)) := h.1
    simpa using h'
  exact ht.differentiableOn (by simp)

variable [CompactSpace X] [T2Space X]

/-- Construct the signed overlap system of a general-position disk family
and apply the integral incidence comparison. -/
theorem disk_cover_cancels
    (c : Fin m → X) (r : Fin m → ℝ)
    (hr : ∀ l, 0 < r l)
    (ht : ∀ l, Metric.closedBall (chartAt ℂ (c l) (c l)) (r l) ⊆
      (chartAt ℂ (c l)).target)
    (hc : ∀ p : X, ∃ l, p ∈ interior (chartDisk (c l) (r l)))
    (hcross : ∀ i j, i < j → OrientedCircleCrossings (c i) (r i) (c j) (r j))
    (htr : ∀ i j k, i < j → j < k → ∀ p : X,
      p ∈ chartCircle (c i) (r i) → p ∈ chartCircle (c j) (r j) →
      p ∉ chartCircle (c k) (r k))
    (V : Fin m → Set X) (w : Fin m → X → PathQuotient X)
    (ho : ∀ i, IsOpen (V i)) (hV : ∀ i, chartDisk (c i) (r i) ⊆ V i)
    (hw : ∀ i, IsPathPrimitive (V i) (w i))
    (n : ℤ) (hn : n ≠ 0) (z : IntegralH1 X) (hz : n • z = 0) : z = 0 := by
  classical
  let K := diskRegion c r
  let Ends : Fin m → Fin m → X → ℝ → Prop :=
    fun i j p σ => CircleEnd (c i) (r i) (K i ∩ K j) p σ
  have hl : HasLocalContractions X := chartedSpace_hasLocalContractions
  have hKV (i : Fin m) : K i ⊆ V i := fun _ hx => hV i hx.1
  have hcover : ∀ p : X, ∃ i, p ∈ K i := by
    apply diskRegion_cover
    intro p
    obtain ⟨i,hi⟩ := hc p
    exact ⟨i,interior_subset hi⟩
  have hpairs (i j : Fin m) (p : Junction K) (hij : i < j)
      (hp : p.val ∈ K i ∩ K j) : Nonempty (SignedArc K Ends i j p) := by
    obtain ⟨σ,q,B,hs,hq,hv,he,he',hpB,hqB,hsub,hconn,hcl,hopen,hu,hsgn⟩ :=
      diskRegion_paired_vertices hr ht hc hcross htr hij hp p.property
    exact ⟨⟨σ,⟨q,hv⟩,B,hs,fun h => hq (congrArg Subtype.val h),he,he',
      hpB,hqB,hsub,hconn,hcl,hopen,hu,hsgn⟩⟩
  let D : OverlapAtlas X m (PathQuotient X) := {
    K := K
    closed := fun i => diskRegion_isClosed c r i (ht i)
    finite := diskRegion_triplePoints_finite ht hcross
    w := w
    near := fun i j x hi hj => primitive_difference_near hl (ho i) (ho j)
      (hw i) (hw j) x (hKV i hi) (hKV j hj)
    Ends := Ends
    pair := fun i j p hij hp => Classical.choice (hpairs i j p hij hp)
    only := fun _ _ _ _ hij hjk hi hj hk =>
      diskRegion_triple_only htr hij hjk hi hj hk
    triple := fun _ i j _ hij hjk hi hj hk =>
      diskRegion_triple_sides hr ht hc hij hjk hi hj hk
        (diskRegion_triple_only htr hij hjk hi hj hk) (hcross i j hij) }
  obtain ⟨a,b,hrel⟩ := D.edge_incidence
  exact integralH1_torsionFree_of_closed_incidence hl a b K V D.closed
    hcover ho hKV w hw D.read (orientedVector D.code) D.vector_near
    D.read_vector hrel n hn z hz

omit [CompactSpace X] [T2Space X] in
theorem chartDisk_mono (x : X) {r s : ℝ} (hrs : r ≤ s) :
    chartDisk x r ⊆ chartDisk x s :=
  fun _ hy => ⟨hy.1,hy.2.trans hrs⟩

/-- No nonzero integral singular one-cycle class is torsion on a compact
complex curve. The argument allows any number of connected components. -/
theorem curve_homology_cancels [IsManifold 𝓘(ℂ, ℂ) ∞ X]
    (n : ℤ) (hn : n ≠ 0) (z : IntegralH1 X) (hz : n • z = 0) : z = 0 := by
  obtain ⟨m,c,a,b,V,w,hd,hc⟩ := exists_chartDisk_cover (X := X)
  have ht (i : Fin m) := (hd i).2.2.1
  obtain ⟨r,hr,hcross,htr⟩ := exists_general_position_radii c a b
    (fun i => (hd i).2.1) ht (fun i j _ t h =>
      countable_bad_chartRadii (lt_trans (hd i).1 h.1) (hd j).1.le
        ((Metric.closedBall_subset_closedBall h.2.le).trans (ht i))
        (holomorphic_curve_transitions (c i) (c j)))
  have hc' (p : X) : ∃ i, p ∈ interior (chartDisk (c i) (r i)) := by
    obtain ⟨i,hi⟩ := hc p
    exact ⟨i,interior_mono (chartDisk_mono _ (hr i).1.le) hi⟩
  exact disk_cover_cancels c r (fun i => lt_trans (hd i).1 (hr i).1)
    (fun i => (Metric.closedBall_subset_closedBall (hr i).2.le).trans (ht i))
    hc' hcross htr V w (fun i => (hd i).2.2.2.1)
    (fun i => (chartDisk_mono _ (hr i).2.le).trans (hd i).2.2.2.2.1)
    (fun i => (hd i).2.2.2.2.2) n hn z hz

/-- Li–Sheng, rank one. Integral singular homology in degree one of a compact
smooth complex curve without boundary is isomorphic to a finite power of ℤ.
The type is the kernel of the endpoint map on paths modulo the boundaries of
continuous singular two-simplices. -/
theorem curveIntegralHomologyFiniteFree (C : Type u) [TopologicalSpace C]
    [T2Space C] [CompactSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ, ℂ) ∞ C] :
    ∃ r : ℕ, Nonempty (IntegralH1 C ≃+ (Fin r → ℤ)) := by
  let _ : Module.Finite ℤ (IntegralH1 C) := curve_integralH1_finite
  let _ : Module.IsTorsionFree ℤ (IntegralH1 C) :=
    Module.IsTorsionFree.of_smul_eq_zero fun n z hz =>
      or_iff_not_imp_left.mpr fun hn => curve_homology_cancels n hn z hz
  let _ : Module.Free ℤ (IntegralH1 C) := Module.free_iff_isTorsionFree.mpr inferInstance
  exact ⟨Module.finrank ℤ (IntegralH1 C),
    ⟨(Module.finBasis ℤ (IntegralH1 C)).equivFun.toAddEquiv⟩⟩

end

end ComplexFiberBundle.Geometry.PeriodMaps.SingularPath
