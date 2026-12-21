import NonlinearBKNMorphism.Geometry.Coupling.AssociatedCurvature
import NonlinearBKNMorphism.Geometry.Coupling.GlobalMinimal

/-!
# Gluing the associated-bundle form on the total space

Two reduction charts over a fixed base point use representatives in the
same K-orbit. Restricting to the fiber before differentiating freezes the
transition element. The vertical blocks agree by the symplectic action,
the mixed blocks vanish, and both horizontal blocks are the comoment
of the same curvature field on the G-quotient. This constructs a global
closed two-form and determines its correction on the base.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Associated
open Filter Set Global HamiltonianAction
open scoped Manifold Topology ContDiff

variable {K L Y E G P Q S X A B : Type*} [Group K] [Group G]
    [MulAction K P] [MulAction G Q] [MulAction K Y] [MulAction G Y]
    [TopologicalSpace K] [NormedAddCommGroup L] [NormedSpace ℝ L] [ChartedSpace L K]
    [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E Y]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [TopologicalSpace X] [ChartedSpace A X]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace S] [ChartedSpace B S]

/-- The original bundle, its reduction and connection. The field
`curv a b` is an equivariant representative of the principal curvature
in two model directions. -/
structure Bundle (K L Y E G P Q S X A B : Type*) [Group K] [Group G]
    [MulAction K P] [MulAction G Q] [MulAction K Y] [MulAction G Y]
    [TopologicalSpace K] [NormedAddCommGroup L] [NormedSpace ℝ L] [ChartedSpace L K]
    [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E Y]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [TopologicalSpace X] [ChartedSpace A X]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace S] [ChartedSpace B S] where
  M : HamiltonianAction K L Y E
  R : Reduction K G P Q Y S
  o : Y
  f : X → S
  q : X ≃ Total G Q Y
  lift : X → B →L[ℝ] A
  split : ∀ x b, D A B f x (lift x b) = b
  curv : B → B → Lifts K P L
  act : ∀ k : K, MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,E) (fun y : Y => k • y)
  preserves : ∀ (k : K) (y : Y) (u v : E),
    M.form (k • y) (D E E (fun z => k • z) y u) (D E E (fun z => k • z) y v) = M.form y u v

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [ContinuousSMul K Y] [FiniteDimensional ℝ L]
    {T : Bundle K L Y E G P Q S X A B}

/-- A reduction frame and the coordinate expressions of the connection
and curvature. The moment and fiber coefficients are from the same
reference action. The curvature condition is only in the image of the
infinitesimal action. No total form or transition rule for one is given. -/
structure Chart (T : Bundle K L Y E G P Q S X A B) where
  c : OpenPartialHomeomorph X (B × E)
  smooth : ContMDiffOn 𝓘(ℝ,A) 𝓘(ℝ,B × E) ∞ c c.source
  invSmooth : ContMDiffOn 𝓘(ℝ,B × E) 𝓘(ℝ,A) ∞ c.symm c.target
  r : S → P
  e : OpenPartialHomeomorph Y E
  base : ∀ s, T.R.π (T.R.embed (r s)) = s
  represents : ∀ x ∈ c.source, T.q x = point G (T.R.embed (r (T.f x))) (e.symm (c x).2)
  slice : ∀ x ∈ c.source, ∀ z, ((c x).1,z) ∈ c.target →
    T.f (c.symm ((c x).1,z)) = T.f x
  F : FiberFrame L E (commutator K)
  M : B → B →L[ℝ] L
  valid : ∀ x ∈ c.source, (c x).2 ∈ F.U
  fiberSmooth : ∀ x ∈ c.source, MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm (c x).2
  symplectic : ∀ x ∈ c.source, ∀ u v,
    F.W (c x).2 ![u,v] = T.M.form (e.symm (c x).2)
      (D E E e.symm (c x).2 u) (D E E e.symm (c x).2 v)
  reg : ∀ x ∈ c.source, ContDiffAt ℝ ∞ F.W (c x).2
  conn : ∀ x ∈ c.source, ContDiffAt ℝ ∞ M (c x).1
  coefficient : F.m = (T.M.normalized T.o).μ ∘ e.symm
  baseD : X → B →L[ℝ] B
  first : ∀ x ∈ c.source, ∀ v, (D A (B × E) c x v).1 = baseD x (D A B T.f x v)
  horizontal : ∀ x ∈ c.source, ∀ a,
    D A (B × E) c x (T.lift x a) = F.horizontal M (baseD x a) (c x)
  curvature : ∀ x ∈ c.source, ∀ a b,
    fields K P L Y E (T.curv a b) (r (T.f x)) = action K L Y E
      (FiberFrame.curvature (commutator K) M (c x).1 (baseD x a) (baseD x b))

namespace Chart

variable (i j : Chart T) {x : X}

def localForm (x : X) : TwoForm A :=
  (i.F.coupled i.M (i.c x)).compContinuousLinearMap (D A (B × E) i.c x)

theorem same_base (hi : x ∈ i.c.source) (hj : x ∈ j.c.source) (k : K)
    (hk : k • i.r (T.f x) = j.r (T.f x)) : j.e.symm (j.c x).2 = k • i.e.symm (i.c x).2 := by
  have h : point G (T.R.embed (j.r (T.f x))) (j.e.symm (j.c x).2) =
      point G (T.R.embed (i.r (T.f x))) (i.e.symm (i.c x).2) :=
    (j.represents x hj).symm.trans (i.represents x hi)
  obtain ⟨g,hg⟩ := Quotient.exact h
  have hp : g • T.R.embed (i.r (T.f x)) = T.R.embed (j.r (T.f x)) := congrArg Prod.fst hg
  have hy : g • i.e.symm (i.c x).2 = j.e.symm (j.c x).2 := congrArg Prod.snd hg
  have eg : T.R.ι k = g := T.R.free (T.R.embed (i.r (T.f x)))
    ((T.R.intertwine k _).symm.trans ((congrArg T.R.embed hk).trans hp.symm))
  rw [← eg, T.R.restricts] at hy
  exact hy.symm

private theorem kernel_parameter (hi : x ∈ i.c.source) (v : A) (hv : D A B T.f x v = 0) :
    ∃ (p : E → X) (z w : E), p z = x ∧ MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,A) p z ∧
      D E A p z w = v ∧ ∀ᶠ t in 𝓝 z, T.f (p t) = T.f x := by
  let l (t : E) := ((i.c x).1,t)
  let z := (i.c x).2
  have ht : l z ∈ i.c.target := i.c.map_source hi
  have hl : DifferentiableAt ℝ l z := differentiableAt_const _ |>.prodMk differentiableAt_id
  have hm : MDifferentiableAt 𝓘(ℝ,B × E) 𝓘(ℝ,A) i.c.symm (i.c x) :=
    (i.invSmooth.contMDiffAt (i.c.open_target.mem_nhds ht)).mdifferentiableAt (by simp)
  have h := hm.comp z (f := l) hl.mdifferentiableAt
  let w := (D A (B × E) i.c x v).2
  refine ⟨i.c.symm ∘ l,z,w,i.c.left_inv hi,h,?_,?_⟩
  · have he : i.c.symm ∘ i.c =ᶠ[𝓝 x] id :=
      (i.c.open_source.eventually_mem hi).mono fun y hy => i.c.left_inv hy
    have ha := he.mfderiv_eq (I := 𝓘(ℝ,A)) (I' := 𝓘(ℝ,A))
    have hc := (i.smooth.contMDiffAt (i.c.open_source.mem_nhds hi)).mdifferentiableAt (by simp)
    rw [mfderiv_comp x hm hc, mfderiv_id] at ha
    have h₁ : fderiv ℝ l z w = D A (B × E) i.c x v := by
      have hd : HasFDerivAt l (ContinuousLinearMap.inr ℝ B E) z :=
        (hasFDerivAt_const (i.c x).1 z).prodMk (hasFDerivAt_id z)
      rw [hd.fderiv]
      refine Prod.ext ?_ rfl
      rw [i.first x hi, hv, map_zero]
      rfl
    unfold D
    rw [mfderiv_comp z (show MDifferentiableAt 𝓘(ℝ,B × E) 𝓘(ℝ,A) i.c.symm (l z) from hm)
      hl.mdifferentiableAt, mfderiv_eq_fderiv]
    exact (congrArg (D (B × E) A i.c.symm (i.c x)) h₁).trans (DFunLike.congr_fun ha v)
  · filter_upwards [hl.continuousAt.preimage_mem_nhds (i.c.open_target.mem_nhds ht)] with t ht'
    exact i.slice x hi t ht'

def fiber (x : X) := i.e.symm (i.c x).2

theorem fiber_diff (hi : x ∈ i.c.source) : MDifferentiableAt 𝓘(ℝ,A) 𝓘(ℝ,E) i.fiber x := by
  have h := (i.smooth.contMDiffAt (i.c.open_source.mem_nhds hi)).mdifferentiableAt (by simp)
  exact (i.fiberSmooth x hi).comp x
    ((differentiableAt_snd (𝕜 := ℝ) (p := i.c x)).mdifferentiableAt.comp x h)

theorem fiber_derivative (hi : x ∈ i.c.source) (v : A) :
    D A E i.fiber x v = D E E i.e.symm (i.c x).2 (D A (B × E) i.c x v).2 := by
  have h := (i.smooth.contMDiffAt (i.c.open_source.mem_nhds hi)).mdifferentiableAt (by simp)
  have q := (differentiableAt_snd (𝕜 := ℝ) (p := i.c x)).mdifferentiableAt
  change mfderiv 𝓘(ℝ,A) 𝓘(ℝ,E) (i.e.symm ∘ Prod.snd ∘ i.c) x v = _
  rw [mfderiv_comp x (i.fiberSmooth x hi) (q.comp x h), mfderiv_comp x q h,
    mfderiv_eq_fderiv, fderiv_snd]
  rfl

/-- On the kernel the transition element can be held fixed while
differentiating. In particular no derivative of a gauge function enters. -/
theorem transition (hi : x ∈ i.c.source) (hj : x ∈ j.c.source) (k : K)
    (hk : k • i.r (T.f x) = j.r (T.f x)) (v : A) (hv : D A B T.f x v = 0) :
    D A E j.fiber x v =
      D E E (fun y => k • y) (i.fiber x) (D A E i.fiber x v) := by
  obtain ⟨p,z,w,hp,hq,hw,hf⟩ := i.kernel_parameter hi v hv
  subst x
  have he : j.fiber ∘ p =ᶠ[𝓝 z] (fun y => k • y) ∘ i.fiber ∘ p := by
    filter_upwards [hq.continuousAt.preimage_mem_nhds (i.c.open_source.mem_nhds hi),
      hq.continuousAt.preimage_mem_nhds (j.c.open_source.mem_nhds hj),hf] with t ht ht' hft
    exact i.same_base j ht ht' k (by rwa [hft])
  have h := he.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,E))
  rw [mfderiv_comp z (j.fiber_diff hj) hq, mfderiv_comp z (T.act k _)
    ((i.fiber_diff hi).comp z hq), mfderiv_comp z (i.fiber_diff hi) hq] at h
  subst v
  exact DFunLike.congr_fun h w

theorem vertical_formula (hi : x ∈ i.c.source) (v w : A)
    (hv : D A B T.f x v = 0) (hw : D A B T.f x w = 0) :
    i.localForm x ![v,w] = T.M.form (i.fiber x) (D A E i.fiber x v) (D A E i.fiber x w) := by
  rw [i.fiber_derivative hi, i.fiber_derivative hi]
  unfold localForm fiber
  rw [eval_comp, ← i.symplectic x hi]
  have h (u : A) (hu : D A B T.f x u = 0) :
      D A (B × E) i.c x u = (0,(D A (B × E) i.c x u).2) := by
    refine Prod.ext ?_ rfl
    rw [i.first x hi, hu, map_zero]
  rw [h v hv, h w hw]
  exact i.F.coupled_vertical _ (i.valid x hi) (i.conn x hi) _ _

theorem vertical_agreement (hi : x ∈ i.c.source) (hj : x ∈ j.c.source) (v w : A)
    (hv : D A B T.f x v = 0) (hw : D A B T.f x w = 0) :
    i.localForm x ![v,w] = j.localForm x ![v,w] := by
  obtain ⟨k,hk⟩ := T.R.small (i.r (T.f x)) (j.r (T.f x))
    ((i.base _).trans (j.base _).symm)
  have he : j.fiber x = k • i.fiber x := i.same_base j hi hj k hk
  rw [i.vertical_formula hi v w hv hw, j.vertical_formula hj v w hv hw,
    he, i.transition j hi hj k hk v hv, i.transition j hi hj k hk w hw]
  exact (T.preserves k _ _ _).symm

theorem mixed (hi : x ∈ i.c.source) (b : B) (v : A) (hv : D A B T.f x v = 0) :
    i.localForm x ![T.lift x b,v] = 0 := by
  have h : D A (B × E) i.c x v = (0,(D A (B × E) i.c x v).2) := by
    refine Prod.ext ?_ rfl
    rw [i.first x hi, hv, map_zero]
  unfold localForm
  rw [eval_comp, i.horizontal x hi, h]
  exact i.F.coupled_mixed _ (i.valid x hi) (i.conn x hi) _ _

variable [IsManifold 𝓘(ℝ,E) 1 Y]

theorem horizontal_formula (hi : x ∈ i.c.source) (a b : B) :
    i.localForm x ![T.lift x a, T.lift x b] =
      -T.M.comoment T.R T.o ((fields K P L Y E).rangeRestrict (T.curv a b)) (T.q x) := by
  unfold localForm
  rw [eval_comp, i.horizontal x hi, i.horizontal x hi, i.represents x hi]
  exact i.F.coupled_comoment i.M T.M T.R T.o (fun _ => i.r (T.f x)) i.e
    i.coefficient (i.valid _ hi) (i.conn _ hi) _ _ _ (i.curvature x hi a b)

omit [IsManifold 𝓘(ℝ,E) 1 Y] in
theorem decompose (hi : x ∈ i.c.source) (a b : B) (u v : A)
    (hu : D A B T.f x u = 0) (hv : D A B T.f x v = 0) :
    i.localForm x ![T.lift x a + u,T.lift x b + v] =
      i.localForm x ![T.lift x a,T.lift x b] + i.localForm x ![u,v] := by
  rw [add_left_two, swap_two _ (T.lift x a), add_left_two, swap_two _ v (T.lift x a),
    i.mixed hi a v hv, swap_two _ u, add_left_two _ (T.lift x b) v u, i.mixed hi b u hu,
    swap_two _ (T.lift x b) (T.lift x a), swap_two _ v u]
  simp

theorem agreement (hi : x ∈ i.c.source) (hj : x ∈ j.c.source) :
    i.localForm x = j.localForm x := by
  apply two_ext
  intro u v
  let b := D A B T.f x
  have hv (w : A) : D A B T.f x (w - T.lift x (b w)) = 0 := by
    rw [map_sub, T.split, show b w = D A B T.f x w from rfl, sub_self]
  have h := i.vertical_agreement j hi hj _ _ (hv u) (hv v)
  have h₁ := i.decompose hi (b u) (b v) _ _ (hv u) (hv v)
  have h₂ := j.decompose hj (b u) (b v) _ _ (hv u) (hv v)
  rw [add_sub_cancel, add_sub_cancel, i.horizontal_formula hi, h] at h₁
  rw [add_sub_cancel, add_sub_cancel, j.horizontal_formula hj] at h₂
  exact h₁.trans h₂.symm

omit [IsManifold 𝓘(ℝ,E) 1 Y] in
theorem coupled_smooth (hi : x ∈ i.c.source) :
    ContDiffAt ℝ ∞ (i.F.coupled i.M) (i.c x) := by
  have hW : ContDiffAt ℝ ∞ (fun z : B × E =>
      (i.F.W z.2).compContinuousLinearMap (ContinuousLinearMap.snd ℝ B E)) (i.c x) :=
    (ContinuousAlternatingMap.compContinuousLinearMapCLM
      (ι := Fin 2) (F := ℝ) (ContinuousLinearMap.snd ℝ B E)).contDiff.contDiffAt.comp _
        ((i.reg _ hi).comp _ contDiffAt_snd)
  have hα := i.F.smooth_potential i.M (i.valid _ hi) (i.conn _ hi)
  let l := ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (B × E) ℝ (n := 1)
  have hD := l.contDiff.contDiffAt.comp (i.c x) (hα.fderiv_right (m := ∞) (by simp))
  exact hW.sub hD

/-- A choice of a reduction chart at every point. The following
construction is independent of the choice. -/
structure Cover (T : Bundle K L Y E G P Q S X A B) where
  atPoint : X → Chart T
  mem : ∀ x, x ∈ (atPoint x).c.source

namespace Cover

variable (C : Cover T)

def form : Subfibrations.TwoForm A X := fun x => (C.atPoint x).localForm x

theorem in_chart (i : Chart T) (hi : x ∈ i.c.source) :
    Global.val C.form x = i.localForm x := (C.atPoint x).agreement i (C.mem x) hi

theorem independent (C' : Cover T) : C.form = C'.form := by
  funext x
  exact C.in_chart (C'.atPoint x) (C'.mem x)

private theorem regularPlot {n : ℕ} (p : (Fin n → ℝ) → X) {U : Set (Fin n → ℝ)}
    (ho : IsOpen U) (hp : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ,A) ∞ p U)
    {t : Fin n → ℝ} (ht : t ∈ U) :
    ContDiffAt ℝ ∞ (Subfibrations.onPlot C.form p) t ∧
      extDeriv (Subfibrations.onPlot C.form p) t = 0 := by
  let i := C.atPoint (p t)
  have hi : p t ∈ i.c.source := C.mem _
  let g := i.c ∘ p
  have hg : ContDiffAt ℝ ∞ g t :=
    contMDiffAt_iff_contDiffAt.mp ((i.smooth.contMDiffAt (i.c.open_source.mem_nhds hi)).comp t
      (hp.contMDiffAt (ho.mem_nhds ht)))
  have he : Subfibrations.onPlot C.form p =ᶠ[𝓝 t] fun z =>
      (i.F.coupled i.M (g z)).compContinuousLinearMap (fderiv ℝ g z) := by
    filter_upwards [ho.mem_nhds ht, (hp.contMDiffAt (ho.mem_nhds ht)).continuousAt.preimage_mem_nhds
      (i.c.open_source.mem_nhds hi)] with z hz hzi
    change (Global.val C.form (p z)).compContinuousLinearMap (D (Fin n → ℝ) A p z) = _
    have hm := mfderiv_comp z
      ((i.smooth.contMDiffAt (i.c.open_source.mem_nhds hzi)).mdifferentiableAt (by simp))
      ((hp.contMDiffAt (ho.mem_nhds hz)).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hm
    rw [C.in_chart i hzi, show fderiv ℝ g z = _ from hm]
    rfl
  have hw : ContDiffAt ℝ ∞ (i.F.coupled i.M) (g t) := i.coupled_smooth hi
  constructor
  · have hd := (contMDiffAt_iff_contDiffAt.mpr (hg.fderiv_right (m := ∞) (by simp)))
      |>.compContinuousLinearMapCLM (ι := Fin 2) (F₃ := ℝ)
    have hm := contMDiffAt_iff_contDiffAt.mpr (hw.comp t hg)
    exact (contMDiffAt_iff_contDiffAt.mp (hd.clm_apply hm)).congr_of_eventuallyEq he
  · rw [he.extDeriv_eq, extDeriv_pullback (hw.differentiableAt (by simp)) hg (by simp)]
    have h : extDeriv (i.F.coupled i.M) (g t) = 0 :=
      i.F.coupled_closed i.M (i.valid _ hi) (i.conn _ hi)
    rw [h]
    ext v
    rfl

theorem smooth : Subfibrations.SmoothTwo C.form :=
  fun p _ ho hp _ ht => (C.regularPlot p ho hp ht).1.contDiffWithinAt

theorem closed : Subfibrations.ClosedTwo C.form :=
  fun p _ ho hp _ ht => (C.regularPlot p ho hp ht).2

omit [IsManifold 𝓘(ℝ,E) 1 Y] in
include C in
theorem surjective : Function.Surjective T.f := by
  intro s
  obtain ⟨p,hp⟩ := T.R.cover s
  let x := T.q.symm (point G (T.R.embed p) T.o)
  refine ⟨x,?_⟩
  let i := C.atPoint x
  have h : point G (T.R.embed (i.r (T.f x))) (i.fiber x) = point G (T.R.embed p) T.o :=
    (i.represents x (C.mem x)).symm.trans (T.q.apply_symm_apply _)
  obtain ⟨g,hg⟩ := Quotient.exact h
  have eq : g • T.R.embed p = T.R.embed (i.r (T.f x)) := congrArg Prod.fst hg
  exact (i.base _).symm.trans ((congrArg T.R.π eq.symm).trans
    ((T.R.invariant g _).trans hp))

omit [IsManifold 𝓘(ℝ,E) 1 Y] in
theorem orthogonal (x : X) (a : B) (v : A) (hv : D A B T.f x v = 0) :
    Global.val C.form x ![T.lift x a,v] = 0 := (C.atPoint x).mixed (C.mem x) a v hv

theorem vertical (i : Chart T) (hi : x ∈ i.c.source) (v w : A)
    (hv : D A B T.f x v = 0) (hw : D A B T.f x w = 0) :
    Global.val C.form x ![v,w] =
      T.M.form (i.fiber x) (D A E i.fiber x v) (D A E i.fiber x w) := by
  rw [C.in_chart i hi]
  exact i.vertical_formula hi v w hv hw

/-- The horizontal block of the global form on X has precisely the
coefficient prescribed by the normalized, descended comoment. -/
theorem horizontal (x : X) (a b : B) :
    Global.val C.form x ![T.lift x a,T.lift x b] =
      -T.M.comoment T.R T.o ((fields K P L Y E).rangeRestrict (T.curv a b)) (T.q x) :=
  (C.atPoint x).horizontal_formula (C.mem x) a b

theorem zeta_zero (ζ : Subfibrations.TwoForm B S)
    (h : ∀ x a b, Global.val C.form x ![T.lift x a, T.lift x b] +
      T.M.comoment T.R T.o ((fields K P L Y E).rangeRestrict (T.curv a b)) (T.q x) =
        Global.val ζ (T.f x) ![a,b]) : ζ = 0 := by
  funext s
  obtain ⟨x,rfl⟩ := C.surjective s
  change Global.val ζ (T.f x) = (0 : TwoForm B)
  apply two_ext
  intro a b
  exact (h x a b).symm.trans (by rw [C.horizontal, neg_add_cancel]; rfl)

theorem minimal :
    ∃! ζ : Subfibrations.TwoForm B S, ∀ x a b,
      Global.val C.form x ![T.lift x a, T.lift x b] +
        T.M.comoment T.R T.o ((fields K P L Y E).rangeRestrict (T.curv a b)) (T.q x) =
          Global.val ζ (T.f x) ![a,b] := by
  refine ⟨0, fun x a b => ?_, fun ζ h => C.zeta_zero ζ h⟩
  rw [C.horizontal, neg_add_cancel]
  rfl

omit [IsManifold 𝓘(ℝ,E) 1 Y] in
private theorem vertical_nonzero (i : Chart T) (hi : x ∈ i.c.source) {v : A}
    (hv : D A B T.f x v = 0) (hn : v ≠ 0) : D A E i.fiber x v ≠ 0 := by
  intro hz
  rw [i.fiber_derivative hi] at hz
  have h : (D A (B × E) i.c x v).2 = 0 := by
    apply i.F.nonsingular _ (i.valid x hi)
    intro w
    rw [i.symplectic x hi, i.symplectic x hi, hz, map_zero, map_zero, map_zero]
  have hc : D A (B × E) i.c x v = 0 := by
    refine Prod.ext ?_ h
    rw [i.first x hi, hv, map_zero]
    rfl
  have he : i.c.symm ∘ i.c =ᶠ[𝓝 x] id :=
    (i.c.open_source.eventually_mem hi).mono fun _ hy => i.c.left_inv hy
  have ha := he.mfderiv_eq (I := 𝓘(ℝ,A)) (I' := 𝓘(ℝ,A))
  rw [mfderiv_comp x
    ((i.invSmooth.contMDiffAt (i.c.open_target.mem_nhds (i.c.map_source hi))).mdifferentiableAt (by simp))
    ((i.smooth.contMDiffAt (i.c.open_source.mem_nhds hi)).mdifferentiableAt (by simp)), mfderiv_id] at ha
  have h' : D (B × E) A i.c.symm (i.c x) (D A (B × E) i.c x v) = v := DFunLike.congr_fun ha v
  exact hn (h'.symm.trans ((congrArg (D (B × E) A i.c.symm (i.c x)) hc).trans (map_zero _)))

abbrev modelJ (I : Subfibrations.AlmostComplex A X) (x : X) : A →ₗ[ℝ] A := I.J x

variable (J : Subfibrations.AlmostComplex A X) (I : B →ₗ[ℝ] B) (j : Y → E →ₗ[ℝ] E)
    (proj : ∀ x v, D A B T.f x (modelJ J x v) = I (D A B T.f x v))
    (lift : ∀ x b, modelJ J x (T.lift x b) = T.lift x (I b))
    (fiber : ∀ x v, D A B T.f x v = 0 →
      D A E (C.atPoint x).fiber x (modelJ J x v) =
        j ((C.atPoint x).fiber x) (D A E (C.atPoint x).fiber x v))

include proj fiber in
theorem positive (h : ∀ y v, v ≠ 0 → 0 < T.M.form y v (j y v))
    (x : X) (v : A) (hv : D A B T.f x v = 0) (hn : v ≠ 0) :
    0 < Global.val C.form x ![v, modelJ J x v] := by
  have hj : D A B T.f x (modelJ J x v) = 0 := by rw [proj, hv, map_zero]
  rw [C.vertical (C.atPoint x) (C.mem x) _ _ hv hj, fiber x v hv]
  exact h _ _ (vertical_nonzero (C.atPoint x) (C.mem x) hv hn)

include proj lift fiber in
/-- A type (1,1) principal curvature in the effective action and an
invariant fiber complex structure suffice for the type of the total form. -/
theorem type_eleven (h : ∀ y v w, T.M.form y (j y v) (j y w) = T.M.form y v w)
    (hF : ∀ a b, fields K P L Y E (T.curv (I a) (I b)) = fields K P L Y E (T.curv a b)) :
    Subfibrations.TypeEleven J C.form := by
  intro x
  change ∀ v w : A, Global.val C.form x ![modelJ J x v, modelJ J x w] =
    Global.val C.form x ![v,w]
  intro v w
  let i := C.atPoint x
  have hi : x ∈ i.c.source := C.mem x
  let b := D A B T.f x
  have ker (v : A) : D A B T.f x (v - T.lift x (b v)) = 0 := by
    rw [map_sub, T.split, show b v = D A B T.f x v from rfl, sub_self]
  have zeroJ (v : A) (hv : b v = 0) : b (modelJ J x v) = 0 := by
    change D A B T.f x _ = _
    rw [proj, show D A B T.f x v = 0 from hv, map_zero]
  have step (a b' : B) (u z : A) (hu : b u = 0) (hz : b z = 0) :
      i.localForm x ![T.lift x (I a) + modelJ J x u, T.lift x (I b') + modelJ J x z] =
        i.localForm x ![T.lift x a + u,T.lift x b' + z] := by
    rw [i.decompose hi _ _ _ _ (zeroJ u hu) (zeroJ z hz), i.decompose hi _ _ _ _ hu hz,
      i.horizontal_formula hi, i.horizontal_formula hi, i.vertical_formula hi _ _ (zeroJ u hu) (zeroJ z hz),
      i.vertical_formula hi _ _ hu hz]
    have eq : (fields K P L Y E).rangeRestrict (T.curv (I a) (I b')) =
        (fields K P L Y E).rangeRestrict (T.curv a b') := Subtype.ext (hF a b')
    unfold i
    rw [fiber x u hu, fiber x z hz, h, eq]
  have t := step (b v) (b w) _ _ (ker v) (ker w)
  have decomp (a : A) :
      T.lift x (I (b a)) + modelJ J x (a - T.lift x (b a)) = modelJ J x a := by
    rw [← lift]
    exact (map_add (modelJ J x) _ _).symm.trans (congrArg (modelJ J x) (add_sub_cancel _ _))
  rw [decomp, decomp, add_sub_cancel, add_sub_cancel] at t
  exact t

end Cover
end Chart
end NonlinearBKNMorphism.Coupling.Associated
