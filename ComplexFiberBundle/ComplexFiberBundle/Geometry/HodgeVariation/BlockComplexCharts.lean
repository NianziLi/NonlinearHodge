import ComplexFiberBundle.Geometry.HodgeVariation.PlaneNijenhuis

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold

namespace ComplexFiberBundle.Geometry.HodgeVariation.SliceNN

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
open SurfaceMarking
variable {B : Opens W} {S : Type*} [TopologicalSpace S] [ChartedSpace Plane S]
  [IsManifold 𝓘(ℝ,Plane) ∞ S]

local notation "A" => W × Plane
local notation "X" => B × S

/-- A smooth family of vertical complex structures with the parameter
Cauchy–Riemann equation, in the original real surface charts. -/
structure BlockStructure (B : Opens W) (S : Type*) [TopologicalSpace S]
    [ChartedSpace Plane S] where
  J : S → W × Plane → Plane →L[ℝ] Plane
  smooth : ∀ x, ContDiffOn ℝ ∞ (J x) (↑B ×ˢ (chartAt Plane x).target)
  square : ∀ x, ∀ p ∈ (↑B ×ˢ (chartAt Plane x).target : Set (W × Plane)),
    ∀ v, J x p (J x p v) = -v
  base : ∀ x, ∀ p ∈ (↑B ×ˢ (chartAt Plane x).target : Set (W × Plane)),
    ∀ b w, fderiv ℝ (fun u => J x (u,p.2)) p.1 (Complex.I • b) w =
      J x p (fderiv ℝ (fun u => J x (u,p.2)) p.1 b w)
  change : ∀ (x y z : S), z ∈ (chartAt Plane x).source → z ∈ (chartAt Plane y).source →
    ∀ (b : B) (v : Plane),
      let L := fderiv ℝ (chartAt Plane y ∘ (chartAt Plane x).symm) (chartAt Plane x z)
      L (J x (b.val,chartAt Plane x z) v) = J y (b.val,chartAt Plane y z) (L v)

namespace BlockStructure

variable (F : BlockStructure B S)

omit [IsManifold 𝓘(ℝ,Plane) ∞ S] [FiniteDimensional ℂ W] in
theorem vertical (x : S) (p : A)
    (hp : p ∈ (↑B ×ˢ (chartAt Plane x).target : Set A)) (v w : Plane) :
    nijenhuis (fun y => F.J x (p.1,y)) p.2 v w = 0 := by
  apply plane_nijenhuis
  · have ho := B.isOpen.prod (chartAt Plane x).open_target
    exact (((F.smooth x).contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp)).comp
      p.2 (((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)).differentiableAt)
  · filter_upwards [(chartAt Plane x).open_target.eventually_mem hp.2] with y hy
    exact F.square x (p.1,y) ⟨hp.1,hy⟩

/-- A relative coordinate in the initial real product model. -/
structure Patch (F : BlockStructure B S) (p : X) where
  c : OpenPartialHomeomorph A (W × ℂ)
  mem : modelChart p p ∈ c.source
  fst : ∀ z, (c z).1 = z.1
  regular : ∀ z ∈ c.source, ContDiffAt ℝ ∞ c z ∧ ContDiffAt ℝ ∞ c.symm (c z) ∧
    ∀ v, fderiv ℝ c z (productJ (F.J p.2) z v) = Complex.I • fderiv ℝ c z v

omit [IsManifold 𝓘(ℝ,Plane) ∞ S] in
theorem patch_exists (p : X) : Nonempty (F.Patch p) := by
  let U : Set A := ↑B ×ˢ (chartAt Plane p.2).target
  have ho : IsOpen U := B.isOpen.prod (chartAt Plane p.2).open_target
  have hp : modelChart p p ∈ U := ⟨p.1.property,(chartAt Plane p.2).map_source
    (mem_chart_source _ _)⟩
  have hn (q : A) (hq : q ∈ U) (v w : A) : nijenhuis (productJ (F.J p.2)) q v w = 0 :=
    nijenhuis_product_slice (((F.smooth p.2).contDiffAt
      (ho.mem_nhds hq)).differentiableAt (by simp)) (F.vertical _ _ hq) (F.base _ _ hq) v w
  obtain ⟨c,hc,-,hf,hr⟩ := relative_coordinates ho hp (productJ_contDiffOn (F.smooth p.2))
    (fun q hq => productJ_square (F.square p.2 q hq)) hn (fun _ _ _ => rfl)
  exact ⟨c,hc,hf,hr⟩

variable (C : ∀ p, F.Patch p)

def toChart (p : X) : OpenPartialHomeomorph X (W × ℂ) :=
  (modelChart p).trans (C p).c

omit [IsManifold 𝓘(ℝ,Plane) ∞ S] [FiniteDimensional ℂ W] in
theorem inChart (p : X) : p ∈ (F.toChart C p).source :=
  ⟨(modelChart_source _ _).mpr (mem_chart_source _ _),(C p).mem⟩

omit [FiniteDimensional ℂ W] in
theorem at_change (p q y : X) (hp : y ∈ (F.toChart C p).source)
    (hq : y ∈ (F.toChart C q).source) :
    DifferentiableAt ℂ (F.toChart C q ∘ (F.toChart C p).symm) (F.toChart C p y) := by
  let u := modelChart q ∘ (modelChart p).symm
  let a := modelChart p y
  let b := modelChart q y
  have he : u a = b := congrArg (modelChart q) ((modelChart p).left_inv hp.1)
  have hi : a ∈ (C p).c.source := hp.2
  have hj : b ∈ (C q).c.source := hq.2
  obtain ⟨hf,hg,hc⟩ := (C p).regular a hi
  obtain ⟨hd,_,hh⟩ := (C q).regular b hj
  obtain ⟨hs,hr⟩ := model_change (p := p) (q := q) (y := y) hp.1 hq.1
  have ht (v : A) : fderiv ℝ u a (productJ (F.J p.2) a v) =
      productJ (F.J q.2) b (fderiv ℝ u a v) := by
    unfold u a
    rw [hr,hr,productJ_apply,productJ_apply]
    exact Prod.ext rfl (F.change p.2 q.2 y.2 hp.1.2 hq.1.2 y.1 v.2)
  apply relative_transition (u := u) (x := a) (C p).c (C q).c hi hf hg _ hs hc _ ht
  · rw [he]
    exact hd
  · rw [he]
    exact hh

theorem on_overlap (p q y : X) (hp : y ∈ (F.toChart C p).source)
    (hq : y ∈ (F.toChart C q).source) :
    AnalyticAt ℂ (F.toChart C q ∘ (F.toChart C p).symm) (F.toChart C p y) := by
  apply analytic_near
  let e := F.toChart C p
  have ht : Tendsto e.symm (𝓝 (e y)) (𝓝 y) := by
    simpa only [e.left_inv hp] using (e.symm.continuousAt (e.map_source hp)).tendsto
  filter_upwards [e.open_target.eventually_mem (e.map_source hp),
    ht.eventually ((F.toChart C q).open_source.eventually_mem hq)] with z hz hz'
  have h := F.at_change C p q (e.symm z) (e.map_target hz) hz'
  rw [show F.toChart C p (e.symm z) = z from e.right_inv hz] at h
  exact h

def charts : RelativeCharts B S where
  E := F.toChart C
  mem := F.inChart C
  fst p y _ := (C p).fst (modelChart p y)
  hol := F.on_overlap C

theorem charts_smooth : (F.charts C).Smooth := by
  constructor
  · intro p y hy
    have hc := (C p).regular (modelChart p y) hy.2
    exact (contMDiffAt_iff_contDiffAt.mpr hc.1).comp y (modelChart_smooth p hy.1)
  · intro p z hz
    have hi := ((C p).regular _ ((C p).c.map_target hz.1)).2.1
    rw [(C p).c.right_inv hz.1] at hi
    exact (modelChart_symm_smooth p hz.2).comp z (contMDiffAt_iff_contDiffAt.mpr hi)

end BlockStructure

end ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
end
