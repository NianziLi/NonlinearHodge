import ComplexFiberBundle.Geometry.ChernConnections.ChernManifoldGluing

/- Li–Sheng, arXiv:2602.13838v3, §2, Lemma 2.2
   (lem:isotrivial_cx_fib_bun).

   The real vertical tangent is the kernel of the manifold differential.
   The local complex structures are pullbacks of multiplication by I
   through the given smooth product trivializations. Their equality on
   overlaps follows by differentiating the holomorphic changes of fiber
   coordinates. Complex manifold atlases on the actual fibers witness
   integrability, with their tangent identifications proved explicitly.

   This establishes the compatible-atlas lemma. For the later parent
   Theorem 1.16 = 6.32, the geometry of an arbitrary curve family, the
   moduli spaces and the nonabelian Hodge comparison remain separate
   constructions. -/

noncomputable section

open Filter Set
open scoped Manifold Topology ContDiff
open NonlinearHodge.PaperGeometry.ChernConnection

namespace NzLean.ComplexGeometry.Lemma22

set_option maxHeartbeats 2700000

section Calculus

variable {M N P E F G H1 H2 H3 : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace H1] [TopologicalSpace H2] [TopologicalSpace H3]
  [TopologicalSpace M] [ChartedSpace H1 M]
  [TopologicalSpace N] [ChartedSpace H2 N]
  [TopologicalSpace P] [ChartedSpace H3 P]

/-- The real manifold differential expressed in the model tangent spaces.
    Separate chart and tangent models accommodate product manifolds. -/
def realD (I : ModelWithCorners ℝ E H1) (J : ModelWithCorners ℝ F H2)
    (u : M → N) (x : M) : E →L[ℝ] F := mfderiv I J u x

private lemma dComp {I : ModelWithCorners ℝ E H1}
    {J : ModelWithCorners ℝ F H2} {K : ModelWithCorners ℝ G H3}
    {u : M → N} {g : N → P} {x : M}
    (hg : MDifferentiableAt J K g (u x))
    (hu : MDifferentiableAt I J u x) (v : E) :
    realD I K (g ∘ u) x v = realD J K g (u x) (realD I J u x v) := by
  exact congrArg (fun L : E →L[ℝ] G => L v) (mfderiv_comp x hg hu)

end Calculus

section ComplexDifferential

variable {V Y Z : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace Y] [ChartedSpace V Y]
  [TopologicalSpace Z] [ChartedSpace V Z]

/-- The underlying real differential of a holomorphic map commutes with I. -/
private lemma holomorphic_real {g : Y → Z} {y : Y}
    (h : MDifferentiableAt 𝓘(ℂ,V) 𝓘(ℂ,V) g y) :
    MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,V) g y ∧
    ∀ v : V, realD 𝓘(ℝ,V) 𝓘(ℝ,V) g y (Complex.I • v) =
      Complex.I • realD 𝓘(ℝ,V) 𝓘(ℝ,V) g y v := by
  let p := chartAt V y y
  let w : V → V := fun t => chartAt V (g y) (g ((chartAt V y).symm t))
  rw [mdifferentiableAt_iff] at h
  have hw : DifferentiableWithinAt ℂ w (Set.range (id : V → V)) p := h.2
  rw [Set.range_id, differentiableWithinAt_univ] at hw
  have hl : HasFDerivAt w ((fderiv ℂ w p).restrictScalars ℝ) p :=
    hw.hasFDerivAt.restrictScalars ℝ
  have hr : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,V) g y := by
    rw [mdifferentiableAt_iff]
    refine ⟨h.1, ?_⟩
    change DifferentiableWithinAt ℝ w (Set.range (id : V → V)) p
    rw [Set.range_id, differentiableWithinAt_univ]
    exact hl.differentiableAt
  have hd : realD 𝓘(ℝ,V) 𝓘(ℝ,V) g y =
      (fderiv ℂ w p).restrictScalars ℝ := by
    unfold realD mfderiv
    rw [if_pos hr]
    change fderivWithin ℝ w (Set.range (id : V → V)) p = _
    rw [Set.range_id, fderivWithin_univ]
    exact hl.fderiv
  refine ⟨hr, ?_⟩
  intro v
  rw [hd]
  exact map_smul (fderiv ℂ w p) Complex.I v

end ComplexDifferential

section Transport

variable (V : Type*) [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  {Y Z : Type*} [TopologicalSpace Y] [ChartedSpace V Y]
  [TopologicalSpace Z]

/-- Transport the complex atlas along a homeomorphism. -/
def pulledCharts (e : Z ≃ₜ Y) : ChartedSpace V Z where
  atlas := {a | ∃ b ∈ atlas V Y, a = e.toOpenPartialHomeomorph.trans b}
  chartAt z := e.toOpenPartialHomeomorph.trans (chartAt V (e z))
  mem_chart_source z := ⟨Set.mem_univ z, mem_chart_source V (e z)⟩
  chart_mem_atlas z := ⟨chartAt V (e z), chart_mem_atlas V (e z), rfl⟩

private lemma cancelCharts (e : Z ≃ₜ Y) (a b : OpenPartialHomeomorph Y V) :
    (e.toOpenPartialHomeomorph.trans a).symm.trans
      (e.toOpenPartialHomeomorph.trans b) = a.symm.trans b := by
  apply OpenPartialHomeomorph.ext
  · intro v
    exact congrArg b (e.apply_symm_apply (a.symm v))
  · intro v
    exact congrArg a (e.apply_symm_apply (b.symm v))
  · ext v
    change ((v ∈ a.target ∧ a.symm v ∈ (Set.univ : Set Y)) ∧
      e.symm (a.symm v) ∈ (Set.univ : Set Z) ∧
      e (e.symm (a.symm v)) ∈ b.source) ↔
      (v ∈ a.target ∧ a.symm v ∈ b.source)
    simp

/-- The transported charts have exactly the original transition maps. -/
private lemma pulled_manifold [hY : IsManifold 𝓘(ℂ,V) ∞ Y] (e : Z ≃ₜ Y) :
    letI := pulledCharts V e
    IsManifold 𝓘(ℂ,V) ∞ Z := by
  letI := pulledCharts V e
  change IsManifold 𝓘(ℂ,V) ∞ Z
  refine { compatible := ?_ }
  intro a b ha hb
  change ∃ i ∈ atlas V Y, a = e.toOpenPartialHomeomorph.trans i at ha
  change ∃ j ∈ atlas V Y, b = e.toOpenPartialHomeomorph.trans j at hb
  obtain ⟨i, hi, rfl⟩ := ha
  obtain ⟨j, hj, rfl⟩ := hb
  rw [cancelCharts V e i j]
  apply StructureGroupoid.compatible <;> assumption

private lemma pulled_holomorphic (e : Z ≃ₜ Y) :
    letI := pulledCharts V e
    MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,V) e ∧
      MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,V) e.symm := by
  letI := pulledCharts V e
  have hid (y : Y) : DifferentiableWithinAt ℂ
      (fun v : V => chartAt V y ((chartAt V y).symm v))
      (Set.range (id : V → V)) (chartAt V y y) := by
    have hi : MDifferentiableAt 𝓘(ℂ,V) 𝓘(ℂ,V) (id : Y → Y) y :=
      mdifferentiableAt_id
    rw [mdifferentiableAt_iff] at hi
    exact hi.2
  constructor
  · intro z
    rw [mdifferentiableAt_iff]
    refine ⟨e.continuous.continuousAt, ?_⟩
    change DifferentiableWithinAt ℂ
      (fun v : V => chartAt V (e z) (e (e.symm ((chartAt V (e z)).symm v))))
      (Set.range (id : V → V)) (chartAt V (e z) (e z))
    simp only [e.apply_symm_apply]
    exact hid (e z)
  · intro y
    rw [mdifferentiableAt_iff]
    refine ⟨e.symm.continuous.continuousAt, ?_⟩
    change DifferentiableWithinAt ℂ
      (fun v : V => chartAt V (e (e.symm y)) (e (e.symm ((chartAt V y).symm v))))
      (Set.range (id : V → V)) (chartAt V y y)
    simp only [e.apply_symm_apply]
    exact hid y

private lemma pulled_derivative (e : Z ≃ₜ Y) (z : Z) :
    letI := pulledCharts V e
    realD 𝓘(ℝ,V) 𝓘(ℝ,V) e z = ContinuousLinearMap.id ℝ V := by
  letI := pulledCharts V e
  change realD 𝓘(ℝ,V) 𝓘(ℝ,V) e z = ContinuousLinearMap.id ℝ V
  have he : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,V) e z :=
    (holomorphic_real ((pulled_holomorphic V e).1 z)).1
  have hi : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,V) (id : Y → Y) (e z) :=
    mdifferentiableAt_id
  have eq : realD 𝓘(ℝ,V) 𝓘(ℝ,V) e z =
      realD 𝓘(ℝ,V) 𝓘(ℝ,V) (id : Y → Y) (e z) := by
    unfold realD mfderiv
    rw [if_pos he, if_pos hi]
    change fderivWithin ℝ
      (fun v : V => chartAt V (e z) (e (e.symm ((chartAt V (e z)).symm v))))
      (Set.range (id : V → V)) (chartAt V (e z) (e z)) = _
    simp only [e.apply_symm_apply]
    rfl
  rw [eq]
  unfold realD
  rw [mfderiv_id]
  rfl

end Transport

section Bundle

variable {X S : Type*} (E B V Y : Type*)
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace S] [ChartedSpace B S]
  [TopologicalSpace Y] [ChartedSpace V Y]

abbrev prodR := ModelWithCorners.prod 𝓘(ℝ,B) 𝓘(ℝ,V)

/-- The project's smooth full-fiber product trivializations. Their
    definition imposes no unitary condition on transition maps. -/
abbrev Frame (f : X → S) :=
  FullUnitaryFrame (E := E) (B := B) (V := V) (Y := Y) f

/-- The relative real tangent space at x. -/
abbrev vertical (f : X → S) (x : X) : Submodule ℝ E :=
  LinearMap.ker (realD 𝓘(ℝ,E) 𝓘(ℝ,B) f x).toLinearMap

abbrev VerticalEnd (f : X → S) :=
  ∀ x : X, (vertical E B f x) →L[ℝ] (vertical E B f x)

variable {E B V Y} {f : X → S}

/-- Restrict a product trivialization to the actual fiber equipped with
    its subspace topology. -/
def fiberMap (A : Frame E B V Y f) (s : S) (hs : s ∈ A.base) :
    {x : X // f x = s} ≃ₜ Y := by
  have src (z : {x : X // f x = s}) : z.val ∈ A.map.source := by
    apply (A.source_iff _).mpr
    rw [z.property]
    exact hs
  have tgt (y : Y) : (s,y) ∈ A.map.target := (A.target_iff _).mpr hs
  have overInv (y : Y) : f (A.map.symm (s,y)) = s :=
    (A.over _ (A.map.map_target (tgt y))).symm.trans
      (congrArg Prod.fst (A.map.right_inv (tgt y)))
  exact
    { toFun := fun z => (A.map z.val).2
      invFun := fun y => ⟨A.map.symm (s,y), overInv y⟩
      left_inv := by
        intro z
        apply Subtype.ext
        change A.map.symm (s,(A.map z.val).2) = z.val
        have p : (s,(A.map z.val).2) = A.map z.val :=
          Prod.ext ((A.over _ (src z)).trans z.property).symm rfl
        rw [p, A.map.left_inv (src z)]
      right_inv := by
        intro y
        exact congrArg Prod.snd (A.map.right_inv (tgt y))
      continuous_toFun := by
        have h : Continuous (fun z : {x : X // f x = s} => A.map z.val) := by
          apply continuous_iff_continuousAt.mpr
          intro z
          exact (A.map.continuousOn.continuousAt
            (A.map.open_source.mem_nhds (src z))).comp continuous_subtype_val.continuousAt
        exact h.snd
      continuous_invFun := by
        have hi : Continuous (fun y : Y => (s,y)) := continuous_const.prodMk continuous_id
        have h : Continuous (fun y : Y => A.map.symm (s,y)) := by
          apply continuous_iff_continuousAt.mpr
          intro y
          exact (A.map.continuousOn_symm.continuousAt
            (A.map.open_target.mem_nhds (tgt y))).comp hi.continuousAt
        exact h.subtype_mk overInv }

/-- On an overlap this is Φₐ,ₛ composed with the inverse of Φᵦ,ₛ. -/
def transition (A C : Frame E B V Y f) (s : S) (y : Y) : Y :=
  (A.map (C.map.symm (s,y))).2

def dFrame (A : Frame E B V Y f) (x : X) : E →L[ℝ] (B × V) :=
  realD 𝓘(ℝ,E) (prodR B V) A.map x

def dBack (A : Frame E B V Y f) (x : X) : (B × V) →L[ℝ] E :=
  realD (prodR B V) 𝓘(ℝ,E) A.map.symm (A.map x)

private lemma dFrame_fst (A : Frame E B V Y f) {x : X}
    (hx : x ∈ A.map.source) (u : E) :
    (dFrame A x u).1 = realD 𝓘(ℝ,E) 𝓘(ℝ,B) f x u := by
  have eq : Prod.fst ∘ A.map =ᶠ[𝓝 x] f := by
    filter_upwards [A.map.open_source.mem_nhds hx] with z hz
    exact A.over z hz
  have h := eq.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,B))
  rw [mfderiv_comp x mdifferentiableAt_fst (A.differentiableAt hx), mfderiv_fst] at h
  exact congrArg (fun L : E →L[ℝ] B => L u) h

private lemma frame_right (A : Frame E B V Y f) {x : X}
    (hx : x ∈ A.map.source) (w : B × V) :
    dFrame A x (dBack A x w) = w := A.deriv_inverse_right hx w

/-- The vertical coordinate of a real tangent vector. -/
def vCoord (A : Frame E B V Y f) (x : X) : (vertical E B f x) →L[ℝ] V :=
  (ContinuousLinearMap.snd ℝ B V).comp
    ((dFrame A x).comp (vertical E B f x).subtypeL)

/-- The inverse vertical coordinate map has image in the kernel of Df. -/
def vLift (A : Frame E B V Y f) {x : X} (hx : x ∈ A.map.source) :
    V →L[ℝ] (vertical E B f x) :=
  ((dBack A x).comp ((0 : V →L[ℝ] B).prod (ContinuousLinearMap.id ℝ V))).codRestrict
    (vertical E B f x) (by
      intro v
      change realD 𝓘(ℝ,E) 𝓘(ℝ,B) f x (dBack A x (0,v)) = 0
      rw [← dFrame_fst A hx, frame_right A hx])

private lemma coord_lift (A : Frame E B V Y f) {x : X}
    (hx : x ∈ A.map.source) (v : V) : vCoord A x (vLift A hx v) = v := by
  change (dFrame A x (dBack A x (0,v))).2 = v
  rw [frame_right A hx]

private lemma lift_coord (A : Frame E B V Y f) {x : X}
    (hx : x ∈ A.map.source) (v : vertical E B f x) :
    vLift A hx (vCoord A x v) = v := by
  apply Subtype.ext
  change dBack A x (0,(dFrame A x v.val).2) = v.val
  have hv : (dFrame A x v.val).1 = 0 := (dFrame_fst A hx v.val).trans v.property
  have hp : (0,(dFrame A x v.val).2) = dFrame A x v.val := Prod.ext hv.symm rfl
  rw [hp]
  exact A.deriv_inverse_left hx v.val

private lemma coord_injective (A : Frame E B V Y f) {x : X}
    (hx : x ∈ A.map.source) : Function.Injective (vCoord A x) := by
  intro u v h
  exact (lift_coord A hx u).symm.trans
    ((congrArg (vLift A hx) h).trans (lift_coord A hx v))

private def verticalEquiv (A : Frame E B V Y f) {x : X}
    (hx : x ∈ A.map.source) : V ≃L[ℝ] (vertical E B f x) where
  toFun := vLift A hx
  invFun := vCoord A x
  left_inv := coord_lift A hx
  right_inv := lift_coord A hx
  map_add' := fun u v => map_add (vLift A hx) u v
  map_smul' := fun r u => map_smul (vLift A hx) r u
  continuous_toFun := (vLift A hx).continuous
  continuous_invFun := (vCoord A x).continuous

private lemma insert_md (s : S) (y : Y) :
    MDifferentiableAt 𝓘(ℝ,V) (prodR B V) (fun z : Y => (s,z)) y := by
  have hc : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,B) (fun _ : Y => s) y := by
    apply mdifferentiableAt_const
  have hi : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,V) (id : Y → Y) y :=
    mdifferentiableAt_id
  exact hc.prodMk hi

private lemma insert_d (s : S) (y : Y) (v : V) :
    realD 𝓘(ℝ,V) (prodR B V) (fun z : Y => (s,z)) y v = (0,v) := by
  have hi := insert_md (B := B) (V := V) s y
  have hf : MDifferentiableAt (prodR B V) 𝓘(ℝ,B)
      (Prod.fst : S × Y → S) (s,y) := mdifferentiableAt_fst
  have hs : MDifferentiableAt (prodR B V) 𝓘(ℝ,V)
      (Prod.snd : S × Y → Y) (s,y) := mdifferentiableAt_snd
  apply Prod.ext
  · have h := dComp (u := fun z : Y => (s,z)) (x := y) hf hi v
    change realD 𝓘(ℝ,V) 𝓘(ℝ,B) (fun _ : Y => s) y v = _ at h
    unfold realD at h
    rw [mfderiv_const, mfderiv_fst] at h
    exact h.symm
  · have h := dComp (u := fun z : Y => (s,z)) (x := y) hs hi v
    change realD 𝓘(ℝ,V) 𝓘(ℝ,V) (id : Y → Y) y v = _ at h
    unfold realD at h
    rw [mfderiv_id, mfderiv_snd] at h
    exact h.symm

private lemma dSnd (p : S × Y) (w : B × V) :
    realD (prodR B V) 𝓘(ℝ,V) (Prod.snd : S × Y → Y) p w = w.2 := by
  unfold realD
  rw [mfderiv_snd] <;> rfl

/-- Differentiate the transition in the fiber variable with the base
    point fixed. The inserted tangent vector has zero base component. -/
private lemma transition_d (A C : Frame E B V Y f) {x : X}
    (ha : x ∈ A.map.source) (hc : x ∈ C.map.source) (v : V) :
    realD 𝓘(ℝ,V) 𝓘(ℝ,V) (transition A C (f x)) (C.map x).2 v =
      vCoord A x (vLift C hc v) := by
  let y := (C.map x).2
  let i : Y → S × Y := fun z => (f x,z)
  let t : Y → X := C.map.symm ∘ i
  let r : Y → S × Y := A.map ∘ t
  have ip : i y = C.map x := Prod.ext (C.over x hc).symm rfl
  have tx : t y = x := (congrArg C.map.symm ip).trans (C.map.left_inv hc)
  have hi : MDifferentiableAt 𝓘(ℝ,V) (prodR B V) i y :=
    insert_md (B := B) (V := V) (f x) y
  have hc' : MDifferentiableAt (prodR B V) 𝓘(ℝ,E) C.map.symm (i y) := by
    rw [ip]
    exact C.inverse_differentiableAt (C.map.map_source hc)
  have ht : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,E) t y := hc'.comp y hi
  have ha' : MDifferentiableAt 𝓘(ℝ,E) (prodR B V) A.map (t y) := by
    rw [tx]
    exact A.differentiableAt ha
  have hr : MDifferentiableAt 𝓘(ℝ,V) (prodR B V) r y := ha'.comp y ht
  have hs : MDifferentiableAt (prodR B V) 𝓘(ℝ,V) Prod.snd (r y) :=
    mdifferentiableAt_snd
  have di : realD 𝓘(ℝ,V) (prodR B V) i y v = (0,v) :=
    insert_d (B := B) (V := V) (f x) y v
  have dt : realD 𝓘(ℝ,V) 𝓘(ℝ,E) t y v = dBack C x (0,v) := by
    change realD 𝓘(ℝ,V) 𝓘(ℝ,E) (C.map.symm ∘ i) y v = _
    rw [dComp hc' hi v, ip, di] <;> rfl
  have dr : realD 𝓘(ℝ,V) (prodR B V) r y v =
      dFrame A x (dBack C x (0,v)) := by
    change realD 𝓘(ℝ,V) (prodR B V) (A.map ∘ t) y v = _
    rw [dComp ha' ht v, tx, dt] <;> rfl
  change realD 𝓘(ℝ,V) 𝓘(ℝ,V) (Prod.snd ∘ r) y v = _
  rw [dComp hs hr v, dSnd, dr] <;> rfl

variable [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]

private def rotation : V →L[ℝ] V :=
  (Complex.I • ContinuousLinearMap.id ℂ V).restrictScalars ℝ

/-- The local pullback Φₐ,ₛ* J_Y on the relative real tangent. -/
def pullI (A : Frame E B V Y f) {x : X} (hx : x ∈ A.map.source) :
    (vertical E B f x) →L[ℝ] (vertical E B f x) :=
  (vLift A hx).comp ((rotation (V := V)).comp (vCoord A x))

private lemma coord_pull (A : Frame E B V Y f) {x : X}
    (hx : x ∈ A.map.source) (v : vertical E B f x) :
    vCoord A x (pullI A hx v) = Complex.I • vCoord A x v :=
  coord_lift A hx (Complex.I • vCoord A x v)

/-- The equality of the two pullbacks on an overlap follows from the
    complex linearity of the differential of the fiber transition. -/
private lemma pull_agrees (A C : Frame E B V Y f) {x : X}
    (ha : x ∈ A.map.source) (hc : x ∈ C.map.source)
    (hol : MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,V) (transition A C (f x))) :
    pullI A ha = pullI C hc := by
  apply ContinuousLinearMap.ext
  intro v
  apply coord_injective A ha
  rw [coord_pull A ha]
  have h := (holomorphic_real (hol ((C.map x).2))).2 (vCoord C x v)
  rw [transition_d A C ha hc (Complex.I • vCoord C x v),
    transition_d A C ha hc (vCoord C x v), lift_coord C hc v] at h
  exact h.symm

/-- Intertwining with J_Y in a specified product trivialization. -/
def Compatible (A : Frame E B V Y f) (J : VerticalEnd E B f) : Prop :=
  ∀ x ∈ A.map.source, ∀ v : vertical E B f x,
    vCoord A x (J x v) = Complex.I • vCoord A x v

/-- Smooth vertical coefficients on the total-space patch. The same
    smooth coefficient represents the endomorphism after passage to any
    fixed holomorphic coordinate on Y. Thus the smoothness test includes
    variation in both base and fiber variables. -/
def SmoothIn (A : Frame E B V Y f) (J : VerticalEnd E B f) : Prop :=
  ∃ L : X → V →L[ℝ] V,
    ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,V →L[ℝ] V) ∞ L A.map.source ∧
    (∀ x ∈ A.map.source, ∀ v : vertical E B f x,
      vCoord A x (J x v) = L x (vCoord A x v)) ∧
    ∀ x ∈ A.map.source, ∀ c : Y → V,
      MDifferentiableAt 𝓘(ℂ,V) 𝓘(ℂ,V) c (A.map x).2 →
      ∀ v : vertical E B f x,
        realD 𝓘(ℝ,V) 𝓘(ℝ,V) c (A.map x).2 (vCoord A x (J x v)) =
          L x (realD 𝓘(ℝ,V) 𝓘(ℝ,V) c (A.map x).2 (vCoord A x v))

private lemma smooth_of_compatible (A : Frame E B V Y f) (J : VerticalEnd E B f)
    (h : Compatible A J) : SmoothIn A J := by
  refine ⟨fun _ => rotation (V := V), ?_, ?_, ?_⟩
  · exact contMDiff_const.contMDiffOn
  · intro x hx v
    exact h x hx v
  · intro x hx c hc v
    rw [h x hx v]
    exact (holomorphic_real hc).2 (vCoord A x v)

/-- The differential of the fiber inclusion identifies its real tangent
    with the entire vertical tangent and carries its canonical complex
    structure to J. -/
def TangentMatch (s : S) (J : VerticalEnd E B f)
    [ChartedSpace V {x : X // f x = s}] : Prop :=
  ∀ z : {x : X // f x = s},
    MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,E)
      (Subtype.val : {x : X // f x = s} → X) z ∧
    ∃ T : V ≃L[ℝ] (vertical E B f z.val),
      (∀ u : V, realD 𝓘(ℝ,V) 𝓘(ℝ,E)
        (Subtype.val : {x : X // f x = s} → X) z u = (T u).val) ∧
      ∀ u : V, J z.val (T u) = T (Complex.I • u)

private lemma pulled_tangents (A : Frame E B V Y f) (s : S) (hs : s ∈ A.base)
    (J : VerticalEnd E B f) (hJ : Compatible A J) :
    letI := pulledCharts V (fiberMap A s hs)
    TangentMatch (V := V) s J := by
  let e := fiberMap A s hs
  letI := pulledCharts V e
  change TangentMatch (V := V) s J
  let i : Y → S × Y := fun y => (s,y)
  let k : {x : X // f x = s} → S × Y := i ∘ e
  have src (z : {x : X // f x = s}) : z.val ∈ A.map.source := by
    apply (A.source_iff _).mpr
    rw [z.property]
    exact hs
  have hk0 (z : {x : X // f x = s}) : k z = A.map z.val :=
    Prod.ext ((A.over _ (src z)).trans z.property).symm rfl
  have eq : A.map.symm ∘ k = (Subtype.val : {x : X // f x = s} → X) := by
    funext z
    exact (congrArg A.map.symm (hk0 z)).trans (A.map.left_inv (src z))
  intro z
  have he : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,V) e z :=
    (holomorphic_real ((pulled_holomorphic V e).1 z)).1
  have hi : MDifferentiableAt 𝓘(ℝ,V) (prodR B V) i (e z) :=
    insert_md (B := B) (V := V) s (e z)
  have hk : MDifferentiableAt 𝓘(ℝ,V) (prodR B V) k z := hi.comp z he
  have ha : MDifferentiableAt (prodR B V) 𝓘(ℝ,E) A.map.symm (k z) := by
    rw [hk0 z]
    exact A.inverse_differentiableAt (A.map.map_source (src z))
  have hm := ha.comp z hk
  rw [eq] at hm
  refine ⟨hm, verticalEquiv A (src z), ?_, ?_⟩
  · intro u
    have dk : realD 𝓘(ℝ,V) (prodR B V) k z u = (0,u) := by
      change realD 𝓘(ℝ,V) (prodR B V) (i ∘ e) z u = _
      rw [dComp hi he u, pulled_derivative V e z]
      exact insert_d (B := B) (V := V) s (e z) u
    have hd := dComp ha hk u
    rw [eq, hk0 z, dk] at hd
    exact hd
  · intro u
    apply coord_injective A (src z)
    change vCoord A z.val (J z.val (vLift A (src z) u)) =
      vCoord A z.val (vLift A (src z) (Complex.I • u))
    rw [hJ z.val (src z), coord_lift A (src z) u,
      coord_lift A (src z) (Complex.I • u)]

variable {ι : Type*}

/-- The quantification over ordered pairs supplies both holomorphic
    directions of each fiber transition. The base parameter is fixed. -/
def HolomorphicChanges (A : ι → Frame E B V Y f) : Prop :=
  ∀ (a b : ι) (s : S), s ∈ (A a).base → s ∈ (A b).base →
    MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,V) (transition (A a) (A b) s)

/-- Integrability is witnessed by a complex manifold atlas on the fiber
    itself. Its induced tangent complex structure is J, and all the given
    fiber trivializations and their inverses are holomorphic. -/
def FiberComplex (A : ι → Frame E B V Y f) (J : VerticalEnd E B f) (s : S) : Prop :=
  ∃ c : ChartedSpace V {x : X // f x = s},
    letI := c
    IsManifold 𝓘(ℂ,V) ∞ {x : X // f x = s} ∧
    TangentMatch (V := V) s J ∧
    ∀ (a : ι) (ha : s ∈ (A a).base),
      MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,V) (fiberMap (A a) s ha) ∧
      MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,V) (fiberMap (A a) s ha).symm

private lemma fiber_complex [IsManifold 𝓘(ℂ,V) ∞ Y]
    (A : ι → Frame E B V Y f) (hol : HolomorphicChanges A)
    (J : VerticalEnd E B f) (hJ : ∀ a, Compatible (A a) J)
    (s : S) (cover : ∃ b, s ∈ (A b).base) : FiberComplex A J s := by
  obtain ⟨b, hb⟩ := cover
  let e := fiberMap (A b) s hb
  letI := pulledCharts V e
  refine ⟨pulledCharts V e, pulled_manifold V e,
    pulled_tangents (A b) s hb J (hJ b), ?_⟩
  intro a ha
  let d := fiberMap (A a) s ha
  have he := pulled_holomorphic V e
  have h₁ : MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,V) (d ∘ e.symm) := hol a b s ha hb
  have h₂ : MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,V) (e ∘ d.symm) := hol b a s hb ha
  constructor
  · have h : MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,V) ((d ∘ e.symm) ∘ e) :=
      fun z => (h₁ (e z)).comp z (he.1 z)
    have eq : (d ∘ e.symm) ∘ e = (d : {x : X // f x = s} → Y) := by
      funext z
      exact congrArg d (e.symm_apply_apply z)
    rw [eq] at h
    exact h
  · have h : MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,V) (e.symm ∘ (e ∘ d.symm)) :=
      fun y => (he.2 (e (d.symm y))).comp y (h₂ y)
    have eq : e.symm ∘ (e ∘ d.symm) = (d.symm : Y → {x : X // f x = s}) := by
      funext y
      exact e.symm_apply_apply (d.symm y)
    rw [eq] at h
    exact h

/-- Biholomorphicity for any complex fiber atlas inducing J forces the
    pullback formula. This proves uniqueness independently of the choices
    made when constructing the glued field. -/
private lemma compatible_of_fibers (A : ι → Frame E B V Y f)
    (J : VerticalEnd E B f) (h : ∀ s, FiberComplex A J s) (a : ι) :
    Compatible (A a) J := by
  intro x hx v
  have hb : f x ∈ (A a).base := ((A a).source_iff x).mp hx
  obtain ⟨c, _, ht, hm⟩ := h (f x)
  letI := c
  let z : {w : X // f w = f x} := ⟨x, rfl⟩
  obtain ⟨hi, T, hT, hI⟩ := ht z
  let e := fiberMap (A a) (f x) hb
  have he : MDifferentiableAt 𝓘(ℂ,V) 𝓘(ℂ,V) e z := (hm a hb).1 z
  let inc : {w : X // f w = f x} → X := Subtype.val
  have hi' : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,E) inc z := hi
  have ha : MDifferentiableAt 𝓘(ℝ,E) (prodR B V) (A a).map (inc z) :=
    (A a).differentiableAt hx
  have hr : MDifferentiableAt 𝓘(ℝ,V) (prodR B V) ((A a).map ∘ inc) z :=
    ha.comp z hi'
  have hs : MDifferentiableAt (prodR B V) 𝓘(ℝ,V) Prod.snd
      (((A a).map ∘ inc) z) := mdifferentiableAt_snd
  have eq (u : V) : realD 𝓘(ℝ,V) 𝓘(ℝ,V) e z u = vCoord (A a) x (T u) := by
    have hd : realD 𝓘(ℝ,V) 𝓘(ℝ,E) inc z u = (T u).val := hT u
    change realD 𝓘(ℝ,V) 𝓘(ℝ,V) (Prod.snd ∘ ((A a).map ∘ inc)) z u = _
    rw [dComp hs hr u, dSnd, dComp ha hi' u, hd] <;> rfl
  obtain ⟨u, hu⟩ := T.surjective v
  have hw := (holomorphic_real he).2 u
  rw [eq (Complex.I • u), eq u, ← hI u, hu] at hw
  exact hw

/-- Li–Sheng, Lemma 2.2. A smooth fiber bundle with a compatible atlas
    has a unique smooth vertical complex structure making every specified
    fiber trivialization biholomorphic. The smooth coefficients are local
    on open product patches, and the fiber complex atlases induce exactly
    J on the kernel of Df. -/
theorem existsUniqueFiberwiseComplexStructure
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℝ,B) ∞ S]
    [IsManifold 𝓘(ℂ,V) ∞ Y]
    (A : ι → Frame E B V Y f)
    (hopen : ∀ a, IsOpen (A a).base)
    (cover : ∀ s : S, ∃ a : ι, s ∈ (A a).base)
    (hol : HolomorphicChanges A) :
    ∃! J : VerticalEnd E B f,
      (∀ (x : X) (v : vertical E B f x), J x (J x v) = -v) ∧
      (∀ s : S, ∃ a : ι, IsOpen (A a).base ∧ s ∈ (A a).base ∧ SmoothIn (A a) J) ∧
      ∀ s : S, FiberComplex A J s := by
  classical
  let b (x : X) : ι := Classical.choose (cover (f x))
  have hb (x : X) : x ∈ (A (b x)).map.source :=
    ((A (b x)).source_iff x).mpr (Classical.choose_spec (cover (f x)))
  let J : VerticalEnd E B f := fun x => pullI (A (b x)) (hb x)
  have hJ (a : ι) : Compatible (A a) J := by
    intro x hx v
    have eq : J x = pullI (A a) hx :=
      pull_agrees (A (b x)) (A a) (hb x) hx
        (hol (b x) a (f x) (((A (b x)).source_iff x).mp (hb x))
          (((A a).source_iff x).mp hx))
    rw [eq]
    exact coord_pull (A a) hx v
  refine ⟨J, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x v
    apply coord_injective (A (b x)) (hb x)
    rw [hJ (b x) x (hb x) (J x v), hJ (b x) x (hb x) v,
      smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
  · intro s
    obtain ⟨a, ha⟩ := cover s
    exact ⟨a, hopen a, ha, smooth_of_compatible (A a) J (hJ a)⟩
  · intro s
    exact fiber_complex A hol J hJ s (cover s)
  · intro K hK
    funext x
    apply ContinuousLinearMap.ext
    intro v
    apply coord_injective (A (b x)) (hb x)
    have hk := compatible_of_fibers A K hK.2.2 (b x)
    rw [hk x (hb x) v, hJ (b x) x (hb x) v]

end Bundle

end NzLean.ComplexGeometry.Lemma22

end
