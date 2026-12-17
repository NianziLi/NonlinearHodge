import ComplexFiberBundle.Geometry.ComplexBundles.SubmersionChart
import ComplexFiberBundle.Geometry.HodgeVariation.Charts.SemisimpleHolomorphicInverse

/-
Nonlinear harmonic bundles, proof of Theorem 6.32, line 2851,
also Theorem 1.16. This is the holomorphic comparison step after choosing
local markings. The fibers and the pullback are actual subtypes of the
given manifolds and their product.
-/

open Filter
open scoped Topology Manifold ContDiff
open NonlinearHodge NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.SemisimpleEnergy

namespace NzLean.VariationNonabelianHodgeStructure

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u

/-- Holomorphicity on an embedded complex submanifold, expressed by local
holomorphic extension in ambient charts. For a submersion fiber, freezing
the base coordinate in a submersion chart gives the local retraction
which extends a holomorphic map from the fiber. -/
def HolomorphicInAmbientChartsAt (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {X Y : Type*} [TopologicalSpace X] [ChartedSpace E X]
    [TopologicalSpace Y] [ChartedSpace F Y]
    {s : X → Prop} (x : X) (y : Y) (f : Subtype s → Y) : Prop :=
  let i := chartAt E x
  let j := chartAt F y
  ∃ g : E → F, g (i x) = j y ∧
    (∀ᶠ z in 𝓝 (i x), DifferentiableAt ℂ g z) ∧
    ∀ᶠ w in 𝓝 x, ∀ hw : s w,
      g (i w) = j (f ⟨w, hw⟩) ∧ f ⟨w, hw⟩ ∈ j.source

/-- The same embedded holomorphicity condition in the product chart of
two manifolds. The pullback of a holomorphic submersion is locally the
graph of the base map in the submersion coordinates. -/
def HolomorphicInProductChartsAt (E S F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {X Z Y : Type*} [TopologicalSpace X] [ChartedSpace E X]
    [TopologicalSpace Z] [ChartedSpace S Z]
    [TopologicalSpace Y] [ChartedSpace F Y]
    {s : X × Z → Prop} (x : X × Z) (y : Y) (f : Subtype s → Y) : Prop :=
  let i : X × Z → E × S := fun w =>
    (chartAt E x.1 w.1, chartAt S x.2 w.2)
  let j := chartAt F y
  ∃ g : E × S → F, g (i x) = j y ∧
    (∀ᶠ z in 𝓝 (i x), DifferentiableAt ℂ g z) ∧
    ∀ᶠ w in 𝓝 x, ∀ hw : s w,
      g (i w) = j (f ⟨w, hw⟩) ∧ f ⟨w, hw⟩ ∈ j.source

private theorem comparisonTendsto {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {x : X} {y : Y}
    (hf : ContinuousAt f x) (h : f x = y) :
    Tendsto f (𝓝 x) (𝓝 y) := by
  subst y
  exact hf

section ModelSpaces

variable {E S F T V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup S] [NormedSpace ℂ S]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup T] [NormedSpace ℂ T]
  [NormedAddCommGroup V] [NormedSpace ℂ V]

private noncomputable def fiberPart (e : E ≃L[ℂ] S × V) : E →L[ℂ] V :=
  (ContinuousLinearMap.snd ℂ S V).comp (e : E →L[ℂ] S × V)

private theorem kernelDimension [FiniteDimensional ℂ E]
    (L : E →L[ℂ] S) (h : Function.Surjective L) :
    Module.finrank ℂ (LinearMap.ker L.toLinearMap) =
      Module.finrank ℂ E - Module.finrank ℂ S := by
  have hr : LinearMap.range L.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr h
  have hk := L.toLinearMap.finrank_range_add_finrank_ker
  rw [hr, finrank_top] at hk
  rw [← hk, Nat.add_sub_cancel_left]

/-- Complete a submersion to a local biholomorphic coordinate system.
The second coordinate is linear in the original model space. -/
private theorem projectionChart [FiniteDimensional ℂ E]
    [FiniteDimensional ℂ S] [FiniteDimensional ℂ V]
    {P : E → S} {x : E} (hp : ContDiffAt ℂ 1 P x)
    (sp : Function.Surjective (fderiv ℂ P x))
    (dim : Module.finrank ℂ V = Module.finrank ℂ E - Module.finrank ℂ S) :
    ∃ (e : E ≃L[ℂ] S × V) (c : OpenPartialHomeomorph E (S × V)),
      (∀ v, (e v).1 = fderiv ℂ P x v) ∧ x ∈ c.source ∧
      (∀ z, c z = (P z, fiberPart e z)) ∧
      (∀ z, z ∈ c.target → DifferentiableAt ℂ c.symm z) ∧
      HasFDerivAt c (e : E →L[ℂ] S × V) x := by
  obtain ⟨e, he⟩ := Submersion.exists_block_equiv (fderiv ℂ P x) sp dim
  let g : E → S × V := fun z => (P z, fiberPart e z)
  have hg : ContDiffAt ℂ 1 g x := hp.prodMk (fiberPart e).contDiff.contDiffAt
  have dg : HasFDerivAt g (e : E →L[ℂ] S × V) x := by
    have hl : (fderiv ℂ P x).prod (fiberPart e) = (e : E →L[ℂ] S × V) := by
      apply ContinuousLinearMap.ext
      intro v
      exact Prod.ext (he v).symm rfl
    rw [← hl]
    exact (hp.differentiableAt one_ne_zero).hasFDerivAt.prodMk (fiberPart e).hasFDerivAt
  obtain ⟨c, hc, eq, _, hi⟩ := Submersion.exists_biholomorphic_chart e hg dg
  refine ⟨e, c, he, hc, fun z => congrFun eq z, hi, ?_⟩
  rw [eq]
  exact dg

/-- Differentials of maps agreeing on a submersion fiber agree on its
vertical tangent space. The local retraction freezes the base coordinate. -/
private theorem levelDerivative [FiniteDimensional ℂ E] [FiniteDimensional ℂ S]
    {P : E → S} {x : E} (hp : ContDiffAt ℂ 1 P x)
    (sp : Function.Surjective (fderiv ℂ P x))
    {f g : E → F} {L M : E →L[ℂ] F}
    (df : HasFDerivAt f L x) (dg : HasFDerivAt g M x)
    (agree : ∀ᶠ a in 𝓝 x, P a = P x → f a = g a)
    (v : E) (hv : fderiv ℂ P x v = 0) : L v = M v := by
  let W := ↥(LinearMap.ker (fderiv ℂ P x).toLinearMap)
  obtain ⟨e, c, he, hc, hval, hi, dc⟩ :=
    projectionChart (V := W) hp sp (kernelDimension (fderiv ℂ P x) sp)
  let j : E → S × W := fun z => (P x, fiberPart e z)
  let J := (0 : E →L[ℂ] S).prod (fiberPart e)
  have d0 : HasFDerivAt (fun _ : E => P x) (0 : E →L[ℂ] S) x := by
    apply hasFDerivAt_const
  have dj : HasFDerivAt j J x := d0.prodMk (fiberPart e).hasFDerivAt
  have jx : j x = c x := (hval x).symm
  have hj : j x ∈ c.target := by
    rw [jx]
    exact c.map_source hc
  let r : E → E := c.symm ∘ j
  let D := fderiv ℂ r x
  have dr : HasFDerivAt r D x :=
    ((hi (j x) hj).comp x dj.differentiableAt).hasFDerivAt
  have rx : r x = x := by
    change c.symm (j x) = x
    rw [jx, c.left_inv hc]
  have cr : c ∘ r =ᶠ[𝓝 x] j := by
    filter_upwards [dj.continuousAt.eventually_mem (c.open_target.mem_nhds hj)] with z hz
    exact c.right_inv hz
  have dc' : HasFDerivAt c (e : E →L[ℂ] S × W) (r x) := by
    rw [rx]
    exact dc
  have eqd : (e : E →L[ℂ] S × W).comp D = J :=
    (dc'.comp x dr).unique (dj.congr_of_eventuallyEq cr)
  have fixes : D v = v := by
    apply e.injective
    have hjv : e (D v) = J v :=
      congrArg (fun l : E →L[ℂ] S × W => l v) eqd
    rw [hjv]
    apply Prod.ext
    · change (0 : S) = (e v).1
      rw [he, hv]
    · rfl
  have restricted : f ∘ r =ᶠ[𝓝 x] g ∘ r := by
    filter_upwards [(comparisonTendsto dr.continuousAt rx).eventually agree, cr]
      with z ha heq
    have hcz : c (r z) = j z := heq
    rw [hval] at hcz
    exact ha (congrArg Prod.fst hcz)
  have df' : HasFDerivAt f L (r x) := by
    rw [rx]
    exact df
  have dg' : HasFDerivAt g M (r x) := by
    rw [rx]
    exact dg
  have dd := (df'.comp x dr).unique ((dg'.comp x dr).congr_of_eventuallyEq restricted)
  have result : L (D v) = M (D v) :=
    congrArg (fun l : E →L[ℂ] F => l v) dd
  rwa [fixes] at result

/-- Differentiate the equations of a map and its inverse on a fiber. -/
private theorem verticalInverseLaw [FiniteDimensional ℂ E] [FiniteDimensional ℂ S]
    {P : E → S} {Q : F → T} {H : E → F} {K : F → E}
    {x : E} {y : F} (hxy : H x = y)
    (hp : ContDiffAt ℂ 1 P x) (sp : Function.Surjective (fderiv ℂ P x))
    (dh : DifferentiableAt ℂ H x) (dk : DifferentiableAt ℂ K y)
    (dq : DifferentiableAt ℂ Q y)
    (hl : ∀ᶠ a in 𝓝 x, P a = P x → K (H a) = a ∧ Q (H a) = Q y) :
    ∀ v, fderiv ℂ P x v = 0 →
      fderiv ℂ K y (fderiv ℂ H x v) = v ∧ fderiv ℂ Q y (fderiv ℂ H x v) = 0 := by
  subst y
  intro v hv
  constructor
  · have did : HasFDerivAt (fun a : E => a) (ContinuousLinearMap.id ℂ E) x :=
      (ContinuousLinearMap.id ℂ E).hasFDerivAt
    exact levelDerivative hp sp (dk.hasFDerivAt.comp x dh.hasFDerivAt) did
      (hl.mono fun a ha h => (ha h).1) v hv
  · have d0 : HasFDerivAt (fun _ : E => Q (H x)) (0 : E →L[ℂ] T) x := by
      apply hasFDerivAt_const
    exact levelDerivative hp sp (dq.hasFDerivAt.comp x dh.hasFDerivAt) d0
      (hl.mono fun a ha h => (ha h).2) v hv

/-- In pullback coordinates a tangent pair consists of the base component
and the free vertical coordinate. Lift the base component first and then
correct the residual vertical component using the inverse fiber derivative. -/
private theorem comparisonBlockBijective
    (P : E →L[ℂ] S) (Q : F →L[ℂ] T) (H : E →L[ℂ] F) (K : F →L[ℂ] E)
    (e : F ≃L[ℂ] T × V) (he : ∀ w, (e w).1 = Q w)
    (sp : Function.Surjective P)
    (left : ∀ v, P v = 0 → K (H v) = v ∧ Q (H v) = 0)
    (right : ∀ w, Q w = 0 → H (K w) = w ∧ P (K w) = 0) :
    Function.Bijective (P.prod ((fiberPart e).comp H)) := by
  constructor
  · intro v w h
    have hp := congrArg (fun z : S × V => z.1) h
    have hv := congrArg (fun z : S × V => z.2) h
    change P v = P w at hp
    change (e (H v)).2 = (e (H w)).2 at hv
    have hk := left (v - w) (by rw [map_sub, hp, sub_self])
    have hz : H (v - w) = 0 := by
      apply e.injective
      rw [map_zero]
      apply Prod.ext
      · exact (he _).trans hk.2
      · change (e (H (v - w))).2 = (0 : V)
        rw [map_sub, map_sub]
        exact sub_eq_zero.mpr hv
    apply sub_eq_zero.mp
    rw [← hk.1, hz, map_zero]
  · rintro ⟨z, w⟩
    obtain ⟨v, hv⟩ := sp z
    let t := e.symm (0, w - (e (H v)).2)
    have ht : e t = (0, w - (e (H v)).2) := e.apply_symm_apply _
    have hq : Q t = 0 := (he t).symm.trans (congrArg Prod.fst ht)
    have hk := right t hq
    refine ⟨v + K t, Prod.ext ?_ ?_⟩
    · change P (v + K t) = z
      rw [map_add, hk.2, add_zero, hv]
    · change (e (H (v + K t))).2 = w
      rw [map_add, hk.1, map_add, ht]
      change (e (H v)).2 + (w - (e (H v)).2) = w
      rw [add_comm, sub_add_cancel]

/-- A local inverse on the actual pullback, extended holomorphically to
an ambient neighborhood. Apply the holomorphic inverse function theorem
to the comparison in submersion coordinates for Q. -/
private theorem localComparisonInverse
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ S]
    [FiniteDimensional ℂ F] [FiniteDimensional ℂ T]
    {P : E → S} {Q : F → T} {H : E → F} {K : F → E} {φ : S → T}
    {x : E} {y : F}
    (cp : ContDiffAt ℂ 1 P x) (sp : Function.Surjective (fderiv ℂ P x))
    (cq : ContDiffAt ℂ 1 Q y) (sq : Function.Surjective (fderiv ℂ Q y))
    (ch : ContDiffAt ℂ 1 H x) (xy : H x = y) (yx : K y = x)
    (dk : DifferentiableAt ℂ K y)
    (over : ∀ᶠ a in 𝓝 x, Q (H a) = φ (P a))
    (left : ∀ᶠ a in 𝓝 x, P a = P x → K (H a) = a)
    (right : ∀ᶠ b in 𝓝 y, Q b = Q y → H (K b) = b ∧ P (K b) = P x) :
    ∃ L : F × S → E, L (y, P x) = x ∧
      (∀ᶠ z in 𝓝 (y, P x), DifferentiableAt ℂ L z) ∧
      ∀ᶠ z in 𝓝 (y, P x), Q z.1 = φ z.2 → H (L z) = z.1 ∧ P (L z) = z.2 := by
  have dp := cp.differentiableAt one_ne_zero
  have dq := cq.differentiableAt one_ne_zero
  have dh := ch.differentiableAt one_ne_zero
  have qy : Q y = φ (P x) := by
    rw [← xy]
    exact over.self_of_nhds
  have left' : ∀ᶠ a in 𝓝 x, P a = P x → K (H a) = a ∧ Q (H a) = Q y := by
    filter_upwards [left, over] with a ha ho
    intro h
    exact ⟨ha h, ho.trans ((congrArg φ h).trans qy.symm)⟩
  have v₁ := verticalInverseLaw xy cp sp dh dk dq left'
  have v₂ := verticalInverseLaw yx cq sq dk dh dp right
  let W := ↥(LinearMap.ker (fderiv ℂ Q y).toLinearMap)
  obtain ⟨e, c, he, cy, hc, _, _⟩ :=
    projectionChart (V := W) cq sq (kernelDimension (fderiv ℂ Q y) sq)
  let f : E → S × W := fun a => (P a, fiberPart e (H a))
  let D := (fderiv ℂ P x).prod ((fiberPart e).comp (fderiv ℂ H x))
  have bij : Function.Bijective D :=
    comparisonBlockBijective (fderiv ℂ P x) (fderiv ℂ Q y)
      (fderiv ℂ H x) (fderiv ℂ K y) e he sp v₁ v₂
  have cf : ContDiffAt ℂ 1 f x :=
    cp.prodMk ((fiberPart e).contDiff.contDiffAt.comp x ch)
  have df : HasFDerivAt f D x :=
    dp.hasFDerivAt.prodMk ((fiberPart e).hasFDerivAt.comp x dh.hasFDerivAt)
  let l : E ≃L[ℂ] S × W :=
    (LinearEquiv.ofBijective D.toLinearMap bij).toContinuousLinearEquiv
  have df' : HasFDerivAt f (l : E →L[ℂ] S × W) x := df
  obtain ⟨d, dx, deq, _, di⟩ := Submersion.exists_biholomorphic_chart l cf df'
  let m : F × S →L[ℂ] S × W :=
    (ContinuousLinearMap.snd ℂ F S).prod
      ((fiberPart e).comp (ContinuousLinearMap.fst ℂ F S))
  let L : F × S → E := d.symm ∘ m
  have center : m (y, P x) = d x := by
    rw [deq]
    change (P x, fiberPart e y) = (P x, fiberPart e (H x))
    rw [xy]
  have mt : m (y, P x) ∈ d.target := by
    rw [center]
    exact d.map_source dx
  have lx : L (y, P x) = x := by
    change d.symm (m (y, P x)) = x
    rw [center, d.left_inv dx]
  have near : ∀ᶠ z in 𝓝 (y, P x), m z ∈ d.target :=
    m.continuous.continuousAt.eventually_mem (d.open_target.mem_nhds mt)
  have reg : ∀ᶠ z in 𝓝 (y, P x), DifferentiableAt ℂ L z :=
    near.mono fun z hz => (di (m z) hz).comp z m.hasFDerivAt.differentiableAt
  have tl : Tendsto L (𝓝 (y, P x)) (𝓝 x) :=
    comparisonTendsto reg.self_of_nhds.continuousAt lx
  have th : Tendsto H (𝓝 x) (𝓝 y) := comparisonTendsto dh.continuousAt xy
  have tf : Tendsto (fun z : F × S => z.1) (𝓝 (y, P x)) (𝓝 y) :=
    continuous_fst.continuousAt
  refine ⟨L, lx, reg, ?_⟩
  filter_upwards [near, tl.eventually over,
    (th.comp tl).eventually_mem (c.open_source.mem_nhds cy),
    tf.eventually_mem (c.open_source.mem_nhds cy)] with z hz ho h₁ h₂
  intro hq
  have value : d (L z) = m z := d.right_inv hz
  rw [deq] at value
  have hpz := congrArg (fun t : S × W => t.1) value
  have hvz := congrArg (fun t : S × W => t.2) value
  change P (L z) = z.2 at hpz
  change fiberPart e (H (L z)) = fiberPart e z.1 at hvz
  refine ⟨c.injOn h₁ h₂ ?_, hpz⟩
  change c (H (L z)) = c z.1
  rw [hc (H (L z)), hc z.1]
  exact Prod.ext (ho.trans ((congrArg φ hpz).trans hq.symm)) hvz

end ModelSpaces

private theorem comparisonCoordinateC1
    (M N : ComplexManifold.{u}) (f : M.carrier → N.carrier)
    (hf : MDifferentiable 𝓘(ℂ,M.model) 𝓘(ℂ,N.model) f) (a : M.carrier) :
    ContDiffAt ℂ 1 (chartAt N.model (f a) ∘ f ∘ (chartAt M.model a).symm)
      (chartAt M.model a a) := by
  have h : ContMDiffAt 𝓘(ℂ,M.model) 𝓘(ℂ,N.model) 1 f a :=
    (analytic_of_holomorphic M N f hf a).of_le le_top
  apply contDiffWithinAt_univ.mp
  simpa [writtenInExtChartAt, mfld_simps] using (contMDiffAt_iff.mp h).2

private theorem comparisonCoordinateSurjective
    (M N : ComplexManifold.{u}) (f : M.carrier → N.carrier)
    (hf : MDifferentiable 𝓘(ℂ,M.model) 𝓘(ℂ,N.model) f) (a : M.carrier)
    (hs : Function.Surjective (mfderiv 𝓘(ℂ,M.model) 𝓘(ℂ,N.model) f a)) :
    Function.Surjective (fderiv ℂ
      (chartAt N.model (f a) ∘ f ∘ (chartAt M.model a).symm) (chartAt M.model a a)) := by
  let d : M.model →L[ℂ] N.model := mfderiv 𝓘(ℂ,M.model) 𝓘(ℂ,N.model) f a
  have hd : HasFDerivAt (chartAt N.model (f a) ∘ f ∘ (chartAt M.model a).symm)
      d (chartAt M.model a a) := by
    simpa [writtenInExtChartAt, mfld_simps, d] using! (hf a).hasMFDerivAt.2
  rw [hd.fderiv]
  exact hs

/-- Transfer the fiber inverse germ to model spaces, apply the local
comparison theorem, and identify the resulting inverse with the global
set-theoretic inverse by uniqueness. -/
private theorem comparisonInverseGerm
    (A U B T : ComplexManifold.{u})
    (p : A.carrier → U.carrier) (q : B.carrier → T.carrier)
    (φ : U.carrier → T.carrier) (H : A.carrier → B.carrier) (a : A.carrier)
    (hp : MDifferentiable 𝓘(ℂ,A.model) 𝓘(ℂ,U.model) p)
    (sp : Function.Surjective (mfderiv 𝓘(ℂ,A.model) 𝓘(ℂ,U.model) p a))
    (hq : MDifferentiable 𝓘(ℂ,B.model) 𝓘(ℂ,T.model) q)
    (sq : Function.Surjective (mfderiv 𝓘(ℂ,B.model) 𝓘(ℂ,T.model) q (H a)))
    (hH : MDifferentiable 𝓘(ℂ,A.model) 𝓘(ℂ,B.model) H)
    (over : ∀ v, q (H v) = φ (p v))
    (k : {v : A.carrier // p v = p a} ≃ {b : B.carrier // q b = φ (p a)})
    (hk : ∀ v, (k v).val = H v.val)
    (kinv : HolomorphicInAmbientChartsAt B.model A.model (H a) a
      (fun b => (k.symm b).val))
    (G : {z : B.carrier × U.carrier // q z.1 = φ z.2} → A.carrier)
    (recover : ∀ (z : {z : B.carrier × U.carrier // q z.1 = φ z.2}) (v : A.carrier),
      H v = z.val.1 → p v = z.val.2 → v = G z) :
    HolomorphicInProductChartsAt B.model U.model A.model (H a, p a) a G := by
  let α := chartAt A.model a
  let β := chartAt B.model (H a)
  let σ := chartAt U.model (p a)
  let τ := chartAt T.model (q (H a))
  let x := α a
  let y := β (H a)
  let P : A.model → U.model := σ ∘ p ∘ α.symm
  let Q : B.model → T.model := τ ∘ q ∘ β.symm
  let f : A.model → B.model := β ∘ H ∘ α.symm
  let ψ : U.model → T.model := τ ∘ φ ∘ σ.symm
  have ma : a ∈ α.source := mem_chart_source _ _
  have mb : H a ∈ β.source := mem_chart_source _ _
  have ms : p a ∈ σ.source := mem_chart_source _ _
  have mt : q (H a) ∈ τ.source := mem_chart_source _ _
  have ax : α.symm x = a := α.left_inv ma
  have byy : β.symm y = H a := β.left_inv mb
  have px : P x = σ (p a) := congrArg (fun t => σ (p t)) ax
  have qy : Q y = τ (q (H a)) := congrArg (fun t => τ (q t)) byy
  have fx : f x = y := congrArg (fun t => β (H t)) ax
  have cp : ContDiffAt ℂ 1 P x := comparisonCoordinateC1 A U p hp a
  have cq : ContDiffAt ℂ 1 Q y := comparisonCoordinateC1 B T q hq (H a)
  have cf : ContDiffAt ℂ 1 f x := comparisonCoordinateC1 A B H hH a
  have sp' : Function.Surjective (fderiv ℂ P x) :=
    comparisonCoordinateSurjective A U p hp a sp
  have sq' : Function.Surjective (fderiv ℂ Q y) :=
    comparisonCoordinateSurjective B T q hq (H a) sq
  have rep : ∃ K : B.model → A.model, K y = x ∧
      (∀ᶠ z in 𝓝 y, DifferentiableAt ℂ K z) ∧
      ∀ᶠ b in 𝓝 (H a), ∀ h : q b = φ (p a),
        K (β b) = α (k.symm ⟨b,h⟩).val ∧ (k.symm ⟨b,h⟩).val ∈ α.source := kinv
  obtain ⟨K, ky, dK, hK⟩ := rep
  have ta : Tendsto α.symm (𝓝 x) (𝓝 a) :=
    comparisonTendsto (α.symm.continuousAt (α.map_source ma)) ax
  have tb : Tendsto β.symm (𝓝 y) (𝓝 (H a)) :=
    comparisonTendsto (β.symm.continuousAt (β.map_source mb)) byy
  have th : Tendsto (fun z => H (α.symm z)) (𝓝 x) (𝓝 (H a)) :=
    (comparisonTendsto (hH a).continuousAt rfl).comp ta
  have tp : Tendsto (fun z => p (α.symm z)) (𝓝 x) (𝓝 (p a)) :=
    (comparisonTendsto (hp a).continuousAt rfl).comp ta
  have tq : Tendsto (fun z => q (β.symm z)) (𝓝 y) (𝓝 (q (H a))) :=
    (comparisonTendsto (hq (H a)).continuousAt rfl).comp tb
  have compat : ∀ᶠ z in 𝓝 x, Q (f z) = ψ (P z) := by
    filter_upwards [th.eventually_mem (β.open_source.mem_nhds mb),
      tp.eventually_mem (σ.open_source.mem_nhds ms)] with z h₁ h₂
    change τ (q (β.symm (β (H (α.symm z))))) = τ (φ (σ.symm (σ (p (α.symm z)))))
    rw [β.left_inv h₁, σ.left_inv h₂, over]
  have left : ∀ᶠ z in 𝓝 x, P z = P x → K (f z) = z := by
    filter_upwards [α.open_target.mem_nhds (α.map_source ma),
      tp.eventually_mem (σ.open_source.mem_nhds ms), th.eventually hK] with z hz hpz hkz
    intro h
    have hpa : p (α.symm z) = p a := σ.injOn hpz ms (h.trans px)
    have hb : q (H (α.symm z)) = φ (p a) :=
      (over (α.symm z)).trans (congrArg φ hpa)
    have ke : k ⟨α.symm z,hpa⟩ = ⟨H (α.symm z),hb⟩ :=
      Subtype.ext (hk ⟨α.symm z,hpa⟩)
    have inv : (k.symm ⟨H (α.symm z),hb⟩).val = α.symm z := by
      rw [← ke, Equiv.symm_apply_apply]
    exact (hkz hb).1.trans ((congrArg α inv).trans (α.right_inv hz))
  have right : ∀ᶠ z in 𝓝 y, Q z = Q y → f (K z) = z ∧ P (K z) = P x := by
    filter_upwards [β.open_target.mem_nhds (β.map_source mb),
      tq.eventually_mem (τ.open_source.mem_nhds mt), tb.eventually hK] with z hz htz hkz
    intro h
    have hqz : q (β.symm z) = q (H a) := τ.injOn htz mt (h.trans qy)
    have hzq := hqz.trans (over a)
    let b : {b : B.carrier // q b = φ (p a)} := ⟨β.symm z,hzq⟩
    have loc : α.symm (K z) = (k.symm b).val := by
      have h₁ : K (β (β.symm z)) = α (k.symm b).val := (hkz hzq).1
      rw [β.right_inv hz] at h₁
      rw [h₁]
      exact α.left_inv (hkz hzq).2
    have hHb : H (k.symm b).val = β.symm z := by
      have ht := hk (k.symm b)
      rw [k.apply_symm_apply] at ht
      exact ht.symm
    constructor
    · change β (H (α.symm (K z))) = z
      rw [loc, hHb, β.right_inv hz]
    · change σ (p (α.symm (K z))) = P x
      rw [loc, (k.symm b).property, px]
  obtain ⟨L, l₀, dL, solvePair⟩ :=
    localComparisonInverse (P := P) (Q := Q) (H := f) (K := K) (φ := ψ)
      cp sp' cq sq' cf fx ky dK.self_of_nhds compat left right
  rw [px] at l₀ dL solvePair
  let c : B.carrier × U.carrier → B.model × U.model := fun z => (β z.1, σ z.2)
  have fstAt : ContinuousAt (fun z : B.carrier × U.carrier => z.1) (H a, p a) :=
    continuous_fst.continuousAt
  have sndAt : ContinuousAt (fun z : B.carrier × U.carrier => z.2) (H a, p a) :=
    continuous_snd.continuousAt
  have tc : Tendsto c (𝓝 (H a, p a)) (𝓝 (y, σ (p a))) := by
    have t₁ : Tendsto (fun z : B.carrier × U.carrier => z.1)
        (𝓝 (H a, p a)) (𝓝 (H a)) := fstAt
    have t₂ : Tendsto (fun z : B.carrier × U.carrier => z.2)
        (𝓝 (H a, p a)) (𝓝 (p a)) := sndAt
    have tβ : Tendsto β (𝓝 (H a)) (𝓝 y) := β.continuousAt mb
    have tσ : Tendsto σ (𝓝 (p a)) (𝓝 (σ (p a))) := σ.continuousAt ms
    have h₁ : ContinuousAt (fun z : B.carrier × U.carrier => β z.1) (H a, p a) :=
      tβ.comp t₁
    have h₂ : ContinuousAt (fun z : B.carrier × U.carrier => σ z.2) (H a, p a) :=
      tσ.comp t₂
    exact h₁.prodMk h₂
  have tl : Tendsto L (𝓝 (y, σ (p a))) (𝓝 x) :=
    comparisonTendsto dL.self_of_nhds.continuousAt l₀
  have ts : Tendsto (fun z => L (c z)) (𝓝 (H a, p a)) (𝓝 x) := tl.comp tc
  refine ⟨L, l₀, dL, ?_⟩
  filter_upwards [fstAt.eventually_mem (β.open_source.mem_nhds mb),
    sndAt.eventually_mem (σ.open_source.mem_nhds ms), tc.eventually solvePair,
    ts.eventually_mem (α.open_target.mem_nhds (α.map_source ma)),
    (th.comp ts).eventually_mem (β.open_source.mem_nhds mb),
    (tp.comp ts).eventually_mem (σ.open_source.mem_nhds ms)]
    with z hb hu hsolve ha' hb' hu'
  intro h
  have hc : Q (c z).1 = ψ (c z).2 := by
    change τ (q (β.symm (β z.1))) = τ (φ (σ.symm (σ z.2)))
    rw [β.left_inv hb, σ.left_inv hu, h]
  let v := α.symm (L (c z))
  have hv₁ : H v = z.1 := β.injOn hb' hb (hsolve hc).1
  have hv₂ : p v = z.2 := σ.injOn hu' hu (hsolve hc).2
  have val : v = G ⟨z,h⟩ := recover ⟨z,h⟩ v hv₁ hv₂
  change L (c z) = α (G ⟨z,h⟩) ∧ G ⟨z,h⟩ ∈ α.source
  rw [← val]
  exact ⟨(α.right_inv ha').symm, α.symm.map_source ha'⟩

/-- The fiberwise holomorphic comparison used in the local marked
presentation in the proof of Theorem 6.32. The forward map on each fiber
is the restriction of the holomorphic map H. Its inverse is holomorphic
on the embedded fiber. The conclusion gives the equivalence with the
actual pullback, both holomorphic forward components, the inverse over U,
and a holomorphic inverse germ at every point of the pullback. -/
theorem fiberwiseHolomorphicComparison
    (A U B T : ComplexManifold.{u})
    (p : A.carrier → U.carrier) (q : B.carrier → T.carrier)
    (φ : U.carrier → T.carrier) (H : A.carrier → B.carrier)
    (hp : MDifferentiable 𝓘(ℂ,A.model) 𝓘(ℂ,U.model) p)
    (sp : ∀ a, Function.Surjective (mfderiv 𝓘(ℂ,A.model) 𝓘(ℂ,U.model) p a))
    (hq : MDifferentiable 𝓘(ℂ,B.model) 𝓘(ℂ,T.model) q)
    (sq : ∀ b, Function.Surjective (mfderiv 𝓘(ℂ,B.model) 𝓘(ℂ,T.model) q b))
    (_hφ : MDifferentiable 𝓘(ℂ,U.model) 𝓘(ℂ,T.model) φ)
    (hH : MDifferentiable 𝓘(ℂ,A.model) 𝓘(ℂ,B.model) H)
    (over : ∀ a, q (H a) = φ (p a))
    (fiber : ∀ u : U.carrier,
      ∃ k : {a : A.carrier // p a = u} ≃ {b : B.carrier // q b = φ u},
        (∀ a, (k a).val = H a.val) ∧
        ∀ b : {b : B.carrier // q b = φ u},
          HolomorphicInAmbientChartsAt B.model A.model b.val (k.symm b).val
            (fun t => (k.symm t).val)) :
    ∃ e : A.carrier ≃ {z : B.carrier × U.carrier // q z.1 = φ z.2},
      (∀ a, (e a).val = (H a, p a)) ∧
      MDifferentiable 𝓘(ℂ,A.model) 𝓘(ℂ,B.model) (fun a => (e a).val.1) ∧
      MDifferentiable 𝓘(ℂ,A.model) 𝓘(ℂ,U.model) (fun a => (e a).val.2) ∧
      (∀ z, H (e.symm z) = z.val.1 ∧ p (e.symm z) = z.val.2) ∧
      ∀ z : {z : B.carrier × U.carrier // q z.1 = φ z.2},
        HolomorphicInProductChartsAt B.model U.model A.model
          z.val (e.symm z) e.symm := by
  classical
  let C : A.carrier → {z : B.carrier × U.carrier // q z.1 = φ z.2} :=
    fun a => ⟨(H a, p a), over a⟩
  have bij : Function.Bijective C := by
    constructor
    · intro a b h
      have pair : (H a, p a) = (H b, p b) := congrArg Subtype.val h
      have hab : p a = p b := congrArg Prod.snd pair
      obtain ⟨k, hk, _⟩ := fiber (p b)
      have eq : k ⟨a,hab⟩ = k ⟨b,rfl⟩ := by
        apply Subtype.ext
        exact (hk ⟨a,hab⟩).trans ((congrArg Prod.fst pair).trans (hk ⟨b,rfl⟩).symm)
      exact congrArg Subtype.val (k.injective eq)
    · intro z
      obtain ⟨k, hk, _⟩ := fiber z.val.2
      obtain ⟨a, ha⟩ := k.surjective ⟨z.val.1,z.property⟩
      have ht : H a.val = z.val.1 := (hk a).symm.trans (congrArg Subtype.val ha)
      exact ⟨a.val, Subtype.ext (Prod.ext ht a.property)⟩
  let e := Equiv.ofBijective C bij
  have back (z : {z : B.carrier × U.carrier // q z.1 = φ z.2}) :
      H (e.symm z) = z.val.1 ∧ p (e.symm z) = z.val.2 := by
    have eq : (H (e.symm z), p (e.symm z)) = z.val :=
      congrArg Subtype.val (e.apply_symm_apply z)
    exact ⟨congrArg Prod.fst eq, congrArg Prod.snd eq⟩
  have recover (z : {z : B.carrier × U.carrier // q z.1 = φ z.2})
      (v : A.carrier) (h₁ : H v = z.val.1) (h₂ : p v = z.val.2) :
      v = e.symm z := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact Subtype.ext (Prod.ext h₁ h₂)
  refine ⟨e, fun _ => rfl, hH, hp, back, ?_⟩
  intro z
  obtain ⟨a, rfl⟩ := e.surjective z
  rw [e.symm_apply_apply]
  obtain ⟨k, hk, hi⟩ := fiber (p a)
  have ke : k ⟨a,rfl⟩ = ⟨H a,over a⟩ := Subtype.ext (hk ⟨a,rfl⟩)
  have ka : (k.symm ⟨H a,over a⟩).val = a := by
    rw [← ke, Equiv.symm_apply_apply]
  have germ := hi ⟨H a,over a⟩
  rw [ka] at germ
  exact comparisonInverseGerm A U B T p q φ H a hp (sp a) hq (sq (H a))
    hH over k hk germ e.symm recover

end NzLean.VariationNonabelianHodgeStructure
