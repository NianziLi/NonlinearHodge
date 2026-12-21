import NonlinearBKNMorphism.Geometry.Coupling.BundleRelative

/-!
# Restricting a smooth submersion chart to one compact fiber

Coordinates on the compact complex fiber come from the second block
of the ambient chart. Smoothness of the inverse follows from positivity
of the pulled-back form and the inverse function theorem.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global.FiberSlice

open Bochner MetricTensor Filter Set
open scoped Topology ContDiff Manifold

variable {B V X S Y : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [TopologicalSpace S]
    [TopologicalSpace Y] [ChartedSpace V Y] [FiniteDimensional ℂ V] [IsManifold 𝓘(ℂ,V) 1 Y]
    {f : X → S} {s : S} {W : Subfibrations.TwoForm (B × V) X}
    (F : FiberSlice V Y f s W)

local instance : IsManifold 𝓘(ℝ,V) ∞ Y := Graphs.realBaseSmooth V Y
local instance : FiniteDimensional ℝ V := Module.Finite.trans (R := ℝ) ℂ V
local notation "E" => B × V

/-- A single chart on the fiber, with its full overlap and no assumption
that the total chart has a rectangular image. -/
structure SliceChart (F : FiberSlice V Y f s W)
    (c : OpenPartialHomeomorph X (B × V)) (q : OpenPartialHomeomorph S B) where
  r : OpenPartialHomeomorph Y V
  source : r.source = F.incl ⁻¹' c.source
  target : r.target = {z : V | (q s,z) ∈ c.target}
  reads : ∀ y, y ∈ r.source → c (F.incl y) = (q s,r y)
  forward : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ r r.source
  inverse : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ r.symm r.target

omit [FiniteDimensional ℂ V] [IsManifold 𝓘(ℂ,V) 1 Y] in
theorem SliceChart.velocity {F : FiberSlice V Y f s W}
    {c : OpenPartialHomeomorph X E} {q : OpenPartialHomeomorph S B}
    (C : SliceChart F c q) (cf : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c c.source)
    (y : Y) (hy : y ∈ C.r.source) (z : V) :
    D E E c (F.incl y) (D V E F.incl y (chartInverse C.r y z)) = (0,z) := by
  have h : c ∘ F.incl =ᶠ[𝓝 y] (fun t : V => (q s,t)) ∘ C.r :=
    (C.r.open_source.eventually_mem hy).mono (fun t ht => C.reads t ht)
  have d := h.mfderiv_eq (I := 𝓘(ℝ,V)) (I' := 𝓘(ℝ,E))
  have hx : F.incl y ∈ c.source := by rwa [C.source] at hy
  have hc := (cf.contMDiffAt (c.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hi : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,E) F.incl y :=
    (F.smooth y).mdifferentiableAt (by simp)
  have hr := (C.forward.contMDiffAt (C.r.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have ht : HasFDerivAt (fun t : V => (q s,t)) (ContinuousLinearMap.inr ℝ B V) (C.r y) :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  rw [mfderiv_comp y hc hi, mfderiv_comp y ht.differentiableAt.mdifferentiableAt hr,
    mfderiv_eq_fderiv,ht.fderiv] at d
  have e : D E E c (F.incl y) (D V E F.incl y (chartInverse C.r y z)) =
      (0,D V V C.r y (chartInverse C.r y z)) := DFunLike.congr_fun d _
  rw [e]
  exact congrArg (fun v => ((0 : B),v)) (forward_chartInverse C.r C.forward C.inverse y hy z)

variable [T2Space X] [CompactSpace Y] [Nonempty Y]

theorem exists_local_slice (F : FiberSlice V Y f s W)
    (c : OpenPartialHomeomorph X (B × V)) (q : OpenPartialHomeomorph S B) (hs : s ∈ q.source)
    (cf : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c c.source)
    (cb : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm c.target)
    (maps : ∀ x, x ∈ c.source → f x ∈ q.source)
    (projects : ∀ x, x ∈ c.source → (c x).1 = q (f x)) :
    Nonempty (SliceChart F c q) := by
  classical
  let R := F.incl ⁻¹' c.source
  let Z := {z : V | (q s,z) ∈ c.target}
  let a (z : V) := (q s,z)
  have ha : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ a :=
    (contDiff_const.prodMk contDiff_id).contMDiff
  have fiber_eq (z : V) (hz : z ∈ Z) : f (c.symm (a z)) = s := by
    apply q.injOn (maps _ (c.map_target hz)) hs
    rw [← projects _ (c.map_target hz),c.right_inv hz]
  let g := fun z : V =>
    if hz : z ∈ Z then F.e.symm ⟨c.symm (a z),fiber_eq z hz⟩ else Classical.arbitrary Y
  have on_Z (z : V) (hz : z ∈ Z) : F.incl (g z) = c.symm (a z) := by
    simp only [incl,g,dite_eq_left hz,Equiv.apply_symm_apply]
  let h (y : Y) := (c (F.incl y)).2
  have reads (y : Y) (hy : y ∈ R) : c (F.incl y) = (q s,h y) :=
    Prod.ext ((projects _ hy).trans (congrArg q (F.projects y))) rfl
  have to_Z : MapsTo h R Z := by
    intro y hy
    change (q s,h y) ∈ c.target
    rw [← reads y hy]
    exact c.map_source hy
  have to_R : MapsTo g Z R := by
    intro z hz
    change F.incl (g z) ∈ c.source
    rw [on_Z _ hz]
    exact c.map_target hz
  have left : LeftInvOn g h R := by
    intro y hy
    apply F.e.injective
    apply Subtype.ext
    change F.incl (g (h y)) = F.incl y
    rw [on_Z _ (to_Z hy),show a (h y) = _ from (reads y hy).symm,c.left_inv hy]
  have right : LeftInvOn h g Z := by
    intro z hz
    unfold h
    rw [on_Z _ hz,c.right_inv hz]
  have hf : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ F.incl := F.smooth
  have hh : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ h R :=
    (ContinuousLinearMap.snd ℝ B V).contDiff.contMDiff.comp_contMDiffOn
      (cf.comp hf.contMDiffOn (fun _ hy => hy))
  have hi : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ (F.incl ∘ g) Z :=
    (cb.comp ha.contMDiffOn (fun _ hz => hz)).congr on_Z

  have he : Continuous F.e := hf.continuous.subtype_mk _
  have hj : ContinuousOn (F.e ∘ g) Z := by
    apply Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
    exact hi.continuousOn
  have hg : ContinuousOn g Z := by
    have hu : Continuous F.e.symm := (he.homeoOfEquivCompactToT2).continuous_symm
    exact (hu.comp_continuousOn hj).congr fun z _ => (F.e.symm_apply_apply _).symm
  let r : OpenPartialHomeomorph Y V :=
    { toFun := h
      invFun := g
      source := R
      target := Z
      map_source' := to_Z
      map_target' := to_R
      left_inv' := left
      right_inv' := right
      continuousOn_toFun := hh.continuousOn
      continuousOn_invFun := hg
      open_source := c.open_source.preimage hf.continuous
      open_target := c.open_target.preimage ha.continuous }
  exact ⟨r,rfl,rfl,reads,hh,F.smooth_inverse r hh hi⟩

end NonlinearBKNMorphism.Coupling.Global.FiberSlice

