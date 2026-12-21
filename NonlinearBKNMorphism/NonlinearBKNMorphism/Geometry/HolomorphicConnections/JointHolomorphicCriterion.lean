import NonlinearBKNMorphism.Geometry.HolomorphicConnections.CompactTangentSamples
import NonlinearBKNMorphism.Geometry.HolomorphicConnections.AveragedProductLift
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexJacobian
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.RealComplexDerivative

import Mathlib.Topology.Instances.Matrix

noncomputable section
open Filter Set
open scoped Classical Topology Manifold ContDiff
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open NonlinearHodge.PaperGeometry MultiComplexRegularity

namespace ComplexFiberBundle.Geometry.HolomorphicConnections.FiniteTangent

variable {B E Y : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [TopologicalSpace Y] [ChartedSpace E Y]

/- Proposition 2.24. The last implication needs joint holomorphicity,
which does not follow from smooth radial transport alone. Here F is
a smooth family of fiber biholomorphisms in projection charts on X.
Each point of the fixed model has its own source and target chart.
The latter changes by a *jointly* holomorphic function of base and fiber.
No holomorphicity of the trivialization in the base is presupposed. -/

def defect (f : B → E) (s u : B) :=
  fderiv ℝ f s (Complex.I • u) - Complex.I • fderiv ℝ f s u

lemma defect_change {f : B → E} {s : B} {g : B × E → E}
    (hf : DifferentiableAt ℝ f s) (hg : DifferentiableAt ℂ g (s,f s)) (u : B) :
    defect (fun t => g (t,f t)) s u = fderiv ℂ g (s,f s) (0,defect f s u) := by
  let L := fderiv ℂ g (s,f s)
  have h : HasFDerivAt (fun t => g (t,f t))
      ((L.restrictScalars ℝ).comp ((ContinuousLinearMap.id ℝ B).prod (fderiv ℝ f s))) s :=
    (hg.hasFDerivAt.restrictScalars ℝ).comp s ((hasFDerivAt_id s).prodMk hf.hasFDerivAt)
  unfold defect
  rw [h.fderiv]
  change L (Complex.I • u, fderiv ℝ f s (Complex.I • u)) -
    Complex.I • L (u, fderiv ℝ f s u) = L _
  rw [← map_smul, ← map_sub]
  simp only [Prod.smul_mk, Prod.mk_sub_mk, sub_self]

lemma joint {F : B × E → E} {s : B} {z : E}
    (h : DifferentiableAt ℝ F (s,z))
    (hz : DifferentiableAt ℂ (fun w => F (s,w)) z)
    (hD : ∀ u, defect (fun t => F (t,z)) s u = 0) :
    DifferentiableAt ℂ F (s,z) := by
  have ds (u : B) : fderiv ℝ F (s,z) (u,0) = fderiv ℝ (fun t => F (t,z)) s u :=
    (DFunLike.congr_fun (h.hasFDerivAt.comp s (hasFDerivAt_prodMk_left (𝕜 := ℝ) s z)).fderiv u).symm
  have dz (w : E) : fderiv ℝ F (s,z) (0,w) = fderiv ℂ (fun x => F (s,x)) z w :=
    DFunLike.congr_fun ((h.hasFDerivAt.comp z (hasFDerivAt_prodMk_right s z)).unique
      (hz.hasFDerivAt.restrictScalars ℝ)) w
  refine differentiableAt_complex_of_real h ?_
  rintro ⟨u,w⟩
  rw [show (u,w) = (u,(0 : E)) + (0,w) by simp, smul_add, map_add, map_add, smul_add]
  simp only [Prod.smul_mk, smul_zero, ds, dz, map_smul]
  rw [sub_eq_zero.mp (hD u)]

structure Family (B E Y : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedSpace ℂ B] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [TopologicalSpace Y] [ChartedSpace E Y] (s : B) where
  F : Y → B × E → E
  G : Y → E → E
  reg : ∀ a, ∀ᶠ p in 𝓝 (s,origin E a), ContDiffAt ℝ ∞ (F a) p ∧
    DifferentiableAt ℂ (fun w => F a (p.1,w)) p.2
  inv_reg : ∀ a, ∀ᶠ w in 𝓝 (F a (s,origin E a)), DifferentiableAt ℂ (G a) w
  left : ∀ a, ∀ᶠ w in 𝓝 (origin E a), G a (F a (s,w)) = w
  right : ∀ a, ∀ᶠ w in 𝓝 (F a (s,origin E a)), F a (s,G a w) = w
  transition : ∀ a : Y, ∀ᶠ x in 𝓝 a, ∃ g : B × E → E,
    DifferentiableAt ℂ g (s,F x (s,origin E x)) ∧
      ∀ᶠ p in 𝓝 (s,origin E x), F a (p.1,change x a p.2) = g (p.1,F x p)

namespace Family
variable {s : B} (H : Family B E Y s)

def D (a : Y) (z : E) (u : B) :=
  defect (fun t => H.F a (t,z)) s u

def pushed (a : Y) (u : B) (z : E) :=
  fderiv ℂ (H.G a) (H.F a (s,z)) (H.D a z u)

def field (u : B) (a : Y) := H.pushed a u (origin E a)

omit [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ E] in
lemma fiber_reg (a : Y) :
    ∀ᶠ z in 𝓝 (origin E a), DifferentiableAt ℂ (fun w => H.F a (s,w)) z := by
  have h : ContinuousAt (fun w : E => (s,w)) (origin E a) :=
    continuousAt_const.prodMk continuousAt_id
  filter_upwards [h.tendsto.eventually (H.reg a)] with z hz
  exact hz.2

omit [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ E] in
lemma inverseD (a : Y) :
    ∀ᶠ z in 𝓝 (origin E a), ∀ v : E, fderiv ℂ (H.G a) (H.F a (s,z))
      (fderiv ℂ (fun w => H.F a (s,w)) z v) = v := by
  have h := (H.fiber_reg a).self_of_nhds.continuousAt
  filter_upwards [H.fiber_reg a, h.tendsto.eventually (H.inv_reg a),
    eventually_eventually_nhds.mpr (H.left a)] with z hz hG hleft
  have e : H.G a ∘ (fun w => H.F a (s,w)) =ᶠ[𝓝 z] id := hleft
  intro v
  exact DFunLike.congr_fun (((hG.hasFDerivAt.comp z hz.hasFDerivAt).fderiv).symm.trans
    (e.fderiv_eq.trans fderiv_id)) v

omit [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ E] in
lemma reconstruct (x : Y) (u : B) :
    fderiv ℂ (fun w => H.F x (s,w)) (origin E x) (H.field u x) =
      H.D x (origin E x) u := by
  have hg := (H.inv_reg x).self_of_nhds
  have hf : DifferentiableAt ℂ (fun w => H.F x (s,w)) (H.G x (H.F x (s,origin E x))) := by
    rw [(H.left x).self_of_nhds]
    exact (H.fiber_reg x).self_of_nhds
  have eq : (fun w => H.F x (s,w)) ∘ H.G x =ᶠ[𝓝 (H.F x (s,origin E x))] id := H.right x
  have hr := (hf.hasFDerivAt.comp _ hg.hasFDerivAt).fderiv.symm.trans
    (eq.fderiv_eq.trans fderiv_id)
  rw [(H.left x).self_of_nhds] at hr
  exact DFunLike.congr_fun hr (H.D x (origin E x) u)

/-- The failure to satisfy the base CR equations transforms as a vector
along the fiber. It has no inhomogeneous derivative-of-transition term. -/
lemma naturality (A : ComplexAtlas E Y) (a : Y) (u : B) :
    ∀ᶠ x in 𝓝 a, H.D a (chartAt E a x) u =
      fderiv ℂ (fun w => H.F a (s,w)) (chartAt E a x)
        (frame E a x (H.field u x)) := by
  have lim : Tendsto (chartAt E a) (𝓝 a) (𝓝 (origin E a)) :=
    ((chartAt E a).continuousAt (mem_chart_source E a)).tendsto
  filter_upwards [H.transition a,(chartAt E a).open_source.eventually_mem (mem_chart_source E a),
    lim.eventually (H.fiber_reg a)] with x hg hx hf
  obtain ⟨g,g₁,g₂⟩ := hg
  have ch : change x a (origin E x) = chartAt E a x := by unfold change; rw [back_origin]
  have eqs : (fun t => H.F a (t,chartAt E a x)) =ᶠ[𝓝 s]
      (fun t => g (t,H.F x (t,origin E x))) := by
    have ht : ContinuousAt (fun t => (t,origin E x)) s :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [ht.tendsto.eventually g₂] with t ht'
    simpa only [ch] using ht'
  have eqz : (fun w => H.F a (s,change x a w)) =ᶠ[𝓝 (origin E x)]
      (fun w => g (s,H.F x (s,w))) := by
    have hw : ContinuousAt (fun w => (s,w)) (origin E x) :=
      continuousAt_const.prodMk continuousAt_id
    exact hw.tendsto.eventually g₂
  have hd : DifferentiableAt ℝ (fun t => H.F x (t,origin E x)) s :=
    (((H.reg x).self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt.comp s
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) s (origin E x))).differentiableAt
  have h₁ : DifferentiableAt ℂ (change x a) (origin E x) :=
    (A x a x (mem_chart_source E x) hx).differentiableAt (by simp)
  have h₂ : DifferentiableAt ℂ (fun w => H.F a (s,w)) (change x a (origin E x)) := ch.symm ▸ hf
  have h₃ := (H.fiber_reg x).self_of_nhds
  have hv := h₂.hasFDerivAt.comp (origin E x) h₁.hasFDerivAt
  have hw := g₁.hasFDerivAt.comp (origin E x) ((hasFDerivAt_const (𝕜 := ℂ) s (origin E x)).prodMk h₃.hasFDerivAt)
  have same := hv.unique (hw.congr_of_eventuallyEq eqz)
  rw [ch] at same
  have eq := DFunLike.congr_fun same (H.field u x)
  change fderiv ℂ (fun w => H.F a (s,w)) (chartAt E a x) (frame E a x (H.field u x)) =
    fderiv ℂ g (s,H.F x (s,origin E x))
      (0,fderiv ℂ (fun w => H.F x (s,w)) (origin E x) (H.field u x)) at eq
  rw [eq,H.reconstruct]
  unfold D
  rw [← defect_change hd g₁ u]
  unfold defect
  rw [eqs.fderiv_eq]

lemma local_formula (A : ComplexAtlas E Y) (a : Y) (u : B) :
    (fun z => atFrame E a z (H.field u)) =ᶠ[𝓝 (origin E a)] H.pushed a u := by
  have lim : Tendsto (chartAt E a).symm (𝓝 (origin E a)) (𝓝 a) :=
    back_limit E (mem_chart_source E a)
  filter_upwards [lim.eventually (H.naturality A a u), H.inverseD a,
    (chartAt E a).open_target.eventually_mem ((chartAt E a).map_source (mem_chart_source E a))]
    with z hz hzi hzt
  rw [(chartAt E a).right_inv hzt] at hz
  unfold pushed
  rw [hz, hzi]
  rfl

variable [FiniteDimensional ℂ E]

omit [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ E] in
lemma hol_D (a : Y) (u : B) :
    ∀ᶠ z in 𝓝 (origin E a), DifferentiableAt ℂ (fun w => H.D a w u) z := by
  have lim : ContinuousAt (fun w : E => (s,w)) (origin E a) :=
    continuousAt_const.prodMk continuousAt_id
  filter_upwards [lim.tendsto.eventually (eventually_eventually_nhds.mpr (H.reg a))] with z hz
  exact (ProductCoordinates.holomorphic_parameter_derivative hz (Complex.I • u)).sub
    (ProductCoordinates.hol_scale Complex.I (ProductCoordinates.holomorphic_parameter_derivative hz u))

omit [IsScalarTower ℝ ℂ B] in
lemma hol_pushed (a : Y) (u : B) :
    ContDiffAt ℂ ∞ (H.pushed a u) (origin E a) := by
  let := FiniteDimensional.completeSpace ℂ E
  have h₁ := (H.fiber_reg a).self_of_nhds.continuousAt
  have h : ∀ᶠ z in 𝓝 (origin E a), DifferentiableAt ℂ (H.pushed a u) z := by
    filter_upwards [H.fiber_reg a, H.hol_D a u,
      h₁.tendsto.eventually (eventually_eventually_nhds.mpr (H.inv_reg a))] with z hz hu hG
    exact ((differentiableAt_jacobian hG).comp z hz).clm_apply hu
  obtain ⟨U,hU,oU,zU⟩ := mem_nhds_iff.mp h
  have don : DifferentiableOn ℂ (H.pushed a u) U :=
    fun _ h' => (show DifferentiableAt ℂ (H.pushed a u) _ from hU h').differentiableWithinAt
  exact (differentiableOn_contDiffOn_complex oU don).contDiffAt (oU.mem_nhds zU)

theorem hol_field (A : ComplexAtlas E Y) (u : B) : H.field u ∈ holFields E Y :=
  fun a => (H.hol_pushed a u).congr_of_eventuallyEq (H.local_formula A a u)

end Family

section Stability
variable {ι : Type*} [Fintype ι]

/-- Stability of separating tests in the fixed coordinates of the sample space. -/
lemma stable_test {P : Type*} [TopologicalSpace P] (b : P)
    (L : P → (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (h : ∀ v i, ContinuousAt (fun t => L t v i) b)
    (id₀ : ∀ v, L b v = v) :
    ∀ᶠ t in 𝓝 b, Function.Injective (L t) := by
  classical
  let M := fun t => LinearMap.toMatrix' (L t)
  have c : ContinuousAt M b := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    exact h (Pi.single j 1) i
  have det : ContinuousAt (fun t => (M t).det) b :=
    (continuous_id.matrix_det (n := ι) (R := ℂ)).continuousAt.comp c
  have eq : L b = LinearMap.id := LinearMap.ext id₀
  have one : M b = 1 := by simp [M,eq]
  have ne : (M b).det ≠ 0 := by simp [one]
  filter_upwards [det.tendsto.eventually (isOpen_ne.mem_nhds ne)] with t ht
  have hi : Function.Injective (M t).mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
    ((M t).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr ht))
  intro x y hxy
  apply hi
  simpa only [M,LinearMap.toMatrix'_mulVec] using hxy

end Stability

omit [IsScalarTower ℝ ℂ B] [NormedSpace ℂ B] in
lemma fiber_derivative_continuous {K : B × E → E} {b : B} {z : E} (v : E)
    (reg : ∀ᶠ p in 𝓝 (b,z), ContDiffAt ℝ ∞ K p ∧
      DifferentiableAt ℂ (fun w => K (p.1,w)) p.2) :
    ContinuousAt (fun t => fderiv ℂ (fun w => K (t,w)) z v) b := by
  have h : ContDiffAt ℝ ∞ (fderiv ℝ K) (b,z) :=
    reg.self_of_nhds.1.fderiv_right (by simp)
  have ht : ContinuousAt (fun t => (t,z)) b := continuousAt_id.prodMk continuousAt_const
  have hc : ContinuousAt (fun t => fderiv ℝ K (t,z) (0,v)) b :=
    (h.continuousAt.comp (f := fun t => (t,z)) ht).clm_apply continuousAt_const
  apply hc.congr_of_eventuallyEq
  filter_upwards [ht.tendsto.eventually reg] with t hK
  have r := ((hK.1.differentiableAt (by simp)).hasFDerivAt.comp z
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) t z)).unique (hK.2.hasFDerivAt.restrictScalars ℝ)
  exact DFunLike.congr_fun r.symm v

lemma defect_vanish {f : B → E} {s : B} (q : E →L[ℂ] ℂ)
    (hf : DifferentiableAt ℝ f s)
    (hq : DifferentiableAt ℂ (fun t => q (f t)) s) (u : B) :
    q (defect f s u) = 0 := by
  have eq := ((q.restrictScalars ℝ).hasFDerivAt.comp s hf.hasFDerivAt).unique
    (hq.hasFDerivAt.restrictScalars ℝ)
  have e (v : B) : q (fderiv ℝ f s v) = fderiv ℂ (fun t => q (f t)) s v :=
    DFunLike.congr_fun eq v
  unfold defect
  rw [map_sub, map_smul q, e, e, map_smul, sub_self]

abbrev Index (E Y : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace Y] [ChartedSpace E Y] := Fin (Module.finrank ℂ (holFields E Y))

def tests (r : Samples E Y) (q : Index E Y → E →L[ℂ] ℂ)
    (K : Index E Y → B × E → E) (t : B) :
    (Index E Y → ℂ) →ₗ[ℂ] (Index E Y → ℂ) :=
  LinearMap.pi fun i => (q i).toLinearMap.comp
    ((fderiv ℂ (fun w => K i (t,w)) (origin E (r.point i))).toLinearMap.comp
      ((LinearMap.proj (r.point i)).comp
        ((holFields E Y).subtype.comp r.coords.symm.toLinearMap)))

variable [FiniteDimensional ℂ E]

/-- For each chosen sample, use the cotangent vector on the target obtained
by transporting the original covector by the inverse at the reference fiber.
The same linear observations work on a neighborhood of the reference base
point. Only these finitely many target charts need to be fixed in advance. -/
theorem finiteNormalization [CompactSpace Y] (A : ComplexAtlas E Y)
    (b : B) (H₀ : Family B E Y b) :
    ∃ (r : Samples E Y) (q : Index E Y → E →L[ℂ] ℂ),
      (∀ i v, q i (fderiv ℂ (fun z => H₀.F (r.point i) (b,z))
        (origin E (r.point i)) v) = r.cov i v) ∧
      ∀ K : Index E Y → B × E → E,
        (∀ i, ∀ᶠ p in 𝓝 (b,origin E (r.point i)), ContDiffAt ℝ ∞ (K i) p ∧
          DifferentiableAt ℂ (fun w => K i (p.1,w)) p.2) →
        (∀ i, ∀ᶠ z in 𝓝 (origin E (r.point i)), K i (b,z) = H₀.F (r.point i) (b,z)) →
        ∀ᶠ s in 𝓝 b, ∀ H : Family B E Y s,
          (∀ i, H.F (r.point i) =ᶠ[𝓝 (s,origin E (r.point i))] K i) →
          (∀ i, DifferentiableAt ℂ (fun t => q i (K i (t,origin E (r.point i)))) s) →
          ∀ a, DifferentiableAt ℂ (H.F a) (s,origin E a) := by
  obtain ⟨r⟩ := (finiteHolomorphicTangent A).2
  let q := fun i => (r.cov i).comp
    (fderiv ℂ (H₀.G (r.point i)) (H₀.F (r.point i) (b,origin E (r.point i))))
  refine ⟨r,q,?_,?_⟩
  · intro i v
    exact congrArg (r.cov i) ((H₀.inverseD (r.point i)).self_of_nhds v)
  intro K smooth initial
  have cont (v : Index E Y → ℂ) (i : Index E Y) :
      ContinuousAt (fun t => tests r q K t v i) b :=
    (q i).continuous.continuousAt.comp
      (fiber_derivative_continuous ((r.coords.symm v).val (r.point i)) (smooth i))
  have start (v : Index E Y → ℂ) : tests r q K b v = v := by
    funext i
    let a := r.point i
    have he : (fun z => K i (b,z)) =ᶠ[𝓝 (origin E a)]
        (fun z => H₀.F a (b,z)) := initial i
    change r.cov i (fderiv ℂ (H₀.G a) (H₀.F a (b,origin E a))
      (fderiv ℂ (fun z => K i (b,z)) (origin E a) ((r.coords.symm v).val a))) = v i
    rw [he.fderiv_eq, (H₀.inverseD a).self_of_nhds]
    exact (r.formula (r.coords.symm v) i).symm.trans (congrFun (r.coords.apply_symm_apply v) i)
  filter_upwards [stable_test b (tests r q K) cont start] with s hs
  intro H agreement obs a
  have reg := (H.reg a).self_of_nhds
  apply joint (reg.1.differentiableAt (by simp)) reg.2
  intro u
  let Z : holFields E Y := ⟨H.field u,H.hol_field A u⟩
  have zero : tests r q K s (r.coords Z) = 0 := by
    funext i
    let x := r.point i
    change q i (fderiv ℂ (fun z => K i (s,z)) (origin E x)
      ((r.coords.symm (r.coords Z)).val x)) = 0
    rw [r.coords.symm_apply_apply]
    have eqz : (fun z => H.F x (s,z)) =ᶠ[𝓝 (origin E x)] (fun z => K i (s,z)) := by
      have hz : ContinuousAt (fun z : E => (s,z)) (origin E x) :=
        continuousAt_const.prodMk continuousAt_id
      exact hz.tendsto.eventually (agreement i)
    rw [← eqz.fderiv_eq]
    change q i (fderiv ℂ (fun z => H.F x (s,z)) (origin E x) (H.field u x)) = 0
    rw [H.reconstruct]
    have hd : DifferentiableAt ℝ (fun t => H.F x (t,origin E x)) s :=
      (((H.reg x).self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt.comp s
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) s (origin E x))).differentiableAt
    apply defect_vanish (q i) hd _ u
    apply (obs i).congr_of_eventuallyEq
    have ht : ContinuousAt (fun t : B => (t,origin E x)) s :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [ht.tendsto.eventually (agreement i)] with t ht'
    exact congrArg (q i) ht'
  have hz : Z = 0 := r.coords.injective (hs (zero.trans
    ((map_zero (tests r q K s)).symm.trans (congrArg (tests r q K s) (map_zero r.coords).symm))))
  have he : H.field u a = 0 := congrFun (congrArg Subtype.val hz) a
  change H.D a (origin E a) u = 0
  rw [← H.reconstruct,he,map_zero]

end ComplexFiberBundle.Geometry.HolomorphicConnections.FiniteTangent
