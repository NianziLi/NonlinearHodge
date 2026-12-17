import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalFrameSquare

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

variable {P E S G ι κ η Z F : Type*}
  [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {A : Atlas P E S G ι} {c : κ → OpenPartialHomeomorph S ℂ}
  {H : Charts G Z η} {e : η} {u v : FixedTensor ι E Z}
  {σ τ : ℂ → P} {z : ℂ} {a b : Z} {d : OpenPartialHomeomorph S ℂ}

variable {κ₀ : Type*} {D : Charts S (Fin 2 → ℝ) κ₀}
set_option maxHeartbeats 2400000

variable [IsTopologicalGroup G] {Q : Parameter} {k : κ}
  {r : Q.Pts → Subtype (stablePair A c H e F)}
  {f : Frames Q (fun _ => P) κ Z}

omit [IsTopologicalGroup G] in
theorem frameGerm_of_family
    (hf : familyIn (D := Q) (fun _ => A) (fun _ => c) H (fun t => (r t).val) f)
    (x : Loc Q) (t : Q.Pts) (ht : (z,t) ∈ f.domain k x) :
    FrameGerm A (c k) (r t).val (f.lift k x t) z (f.coeff k x (z,t)) := by
  refine ⟨(hf.2.1 k x (z,t) ht).1,?_⟩
  have hs : ContinuousAt (fun y : ℂ => (y,t)) z := continuousAt_id.prodMk continuousAt_const
  filter_upwards [hs.eventually ((hf.1 k x).1.mem_nhds ht)] with y hy
  exact (hf.2.1 k x (y,t) hy).1.2.1

theorem fiber_has_square (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (hz : z ∈ (c k).target) (w : Fiber F A c H e) :
    ∃ a : ℂ, classValues hc k z w.val = {a} := by
  obtain ⟨r,hr,f,hf⟩ := w.property
  let o : (Parameter.affine 0).Pts := ⟨0,Set.mem_univ _⟩
  let x : Loc (Parameter.affine 0) := (z,o)
  have hg := frameGerm_of_family (r := r) hf x o ((hf.1 k x).2 hz)
  have heq : Quot.mk _ (r o) = w.val := hr o
  rw [← heq]
  exact ⟨_,classValues_singleton pr hc (r o) hg⟩

/-- Killing square as a genuine scalar on the fixed-curve geometric quotient. -/
def fiberSquare (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (hz : z ∈ (c k).target) (w : Fiber F A c H e) : ℂ :=
  (fiber_has_square pr hc hz w).choose

theorem fiberSquare_from_frame (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (hz : z ∈ (c k).target) (w : Fiber F A c H e)
    (r : Subtype (stablePair A c H e F)) (hr : Quot.mk _ r = w.val)
    (hs : FrameGerm A (c k) r.val σ z a) :
    fiberSquare pr hc hz w = hc.chartKilling a a := by
  have he : classValues hc k z w.val = {fiberSquare pr hc hz w} :=
    (fiber_has_square pr hc hz w).choose_spec
  have he' : classValues hc k z w.val = {hc.chartKilling a a} := by
    rw [← hr]
    exact classValues_singleton pr hc r hs
  exact Set.singleton_injective (he.symm.trans he')

variable [FiniteDimensional ℂ Z]

omit [IsTopologicalGroup G] in
theorem chartKilling_diff (hc : ComplexSemisimple H e)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {m : Y → Z} {t : Y}
    (h : DifferentiableAt ℂ m t) :
    DifferentiableAt ℂ (fun p => hc.chartKilling (m p) (m p)) t := by
  let B : Z →L[ℂ] Z →L[ℂ] ℂ :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp hc.chartKilling).toContinuousLinearMap
  exact (B.hasFDerivAt_of_bilinear h.hasFDerivAt h.hasFDerivAt).differentiableAt

theorem square_on_family (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (hz : z ∈ (c k).target) {q : Q.Pts → Fiber F A c H e}
    (hq : fixed F A c H e Q q) (t : Q.Pts) :
    ParamAt Q (fun y => fiberSquare pr hc hz (q y)) t := by
  obtain ⟨r,hr,f,hf⟩ := hq
  let x : Loc Q := (z,t)
  have hx : x ∈ f.domain k x := (hf.1 k x).2 hz
  obtain ⟨g,hd,he⟩ := (hf.2.1 k x x hx).2
  let m : Coord Q.dim → Z := fun y => g (z,y)
  refine ⟨fun y => hc.chartKilling (m y) (m y),?_,?_⟩
  · have hc' : ContinuousAt (fun y : Coord Q.dim => (z,y)) t.val :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hc'.eventually hd] with y hy
    apply chartKilling_diff hc
    have dy : DifferentiableAt ℂ (fun y : Coord Q.dim => (z,y)) y :=
      (differentiableAt_const _).prodMk differentiableAt_id
    exact hy.comp y dy
  · have hc' : ContinuousAt (fun y : Q.Pts => (z,y)) t :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hc'.eventually he, hc'.eventually ((hf.1 k x).1.mem_nhds hx)] with y hy hy'
    have hh := fiberSquare_from_frame pr hc hz (q y) (r y) (hr y)
      (frameGerm_of_family (r := r) hf x y hy')
    rw [hy] at hh
    exact hh.symm

theorem square_invariant (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (hz : z ∈ (c k).target) (L : Parameter) :
    Invariant (fixed F A c H e) L (fun _ w => some (fiberSquare pr hc hz w)) := by
  intro Q a ha q hq t d hd
  obtain ⟨g,hg,he⟩ := square_on_family pr hc hz hq t
  refine ⟨g,hg,?_⟩
  filter_upwards [he] with y hy
  exact congrArg some hy.symm

theorem square_on_chart (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (hz : z ∈ (c k).target) (C : GeometricChart (fixed F A c H e)) (t : C.D.Pts) :
    ParamAt C.D (fun y => fiberSquare pr hc hz (C.c y)) t := by
  have hp := C.saturated C.D id (ParamHol.ident C.D) ℂ _
    (square_invariant pr hc hz C.D)
  obtain ⟨g,hg,he⟩ := hp t _ rfl
  refine ⟨g,hg,?_⟩
  filter_upwards [he] with y hy
  exact (Option.some.inj hy).symm

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
