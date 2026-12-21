import NonlinearBKNMorphism.Geometry.HolomorphicConnections.SmoothHorizontalAverage
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
Li–Sheng, arXiv:2602.13838v3, §2, Curvature classes, proof of
Proposition 2.24, source line 783.

The mixed derivative calculation differentiates the fiber Cauchy–Riemann
identity in a real base direction and uses symmetry of the second derivative.
The project's CVec convention represents (u + i v)/2 by the pair (u,v).
Consequently readCoord computes the holomorphic coordinate component for
both incl10 and incl01, including the mixed lift in the latter case.
-/

noncomputable section
open Filter
open scoped Manifold ContDiff Topology BigOperators
open NzLean.DifferentialGeometry.Bundle214

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Geometry.HolomorphicConnections

universe u

namespace ProductCoordinates

section MixedDerivatives

variable {E : Type*} {V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V]

/-- A real parameter derivative of a smooth family of holomorphic maps
is holomorphic in the fiber variable. The hypotheses are local on the
product, so they apply on arbitrary overlaps of fiber coordinate charts. -/
theorem holomorphic_parameter_derivative {K : E × V → V} {s : E} {z : V}
    (h : ∀ᶠ p in 𝓝 (s,z), ContDiffAt ℝ ∞ K p ∧
      DifferentiableAt ℂ (fun w => K (p.1,w)) p.2) (d : E) :
    DifferentiableAt ℂ (fun w => fderiv ℝ (fun t => K (t,w)) s d) z := by
  have hf := h.self_of_nhds.1
  have hf₂ : ContDiffAt ℝ ∞ (fderiv ℝ K) (s,z) := hf.fderiv_right (by simp)
  have fiber := hasFDerivAt_prodMk_right (𝕜 := ℝ) s z
  have base := hasFDerivAt_prodMk_left (𝕜 := ℝ) s z
  have emb : ContDiffAt ℝ ∞ (fun w : V => (s,w)) z :=
    contDiffAt_const.prodMk contDiffAt_id
  have embB : ContDiffAt ℝ ∞ (fun t : E => (t,z)) s :=
    contDiffAt_id.prodMk contDiffAt_const
  have hb := pull_near embB.continuousAt h
  have hw := pull_near emb.continuousAt h
  let ev (a : E × V) : ((E × V) →L[ℝ] V) →L[ℝ] V :=
    (ContinuousLinearMap.id ℝ ((E × V) →L[ℝ] V)).flip a
  have evalD (a : E × V) :
      HasFDerivAt (fun p => fderiv ℝ K p a)
        ((ev a).comp (fderiv ℝ (fderiv ℝ K) (s,z))) (s,z) :=
    (ev a).hasFDerivAt.comp (s,z)
      (hf₂.differentiableAt (by simp)).hasFDerivAt
  have smooth : ContDiffAt ℝ ∞ (fun p => fderiv ℝ K p (d,0)) (s,z) :=
    hf₂.clm_apply contDiffAt_const
  have mixed (u : V) :
      fderiv ℝ (fun w => fderiv ℝ K (s,w) (d,0)) z u =
        fderiv ℝ (fderiv ℝ K) (s,z) (d,0) (0,u) := by
    calc
      _ = fderiv ℝ (fderiv ℝ K) (s,z) (0,u) (d,0) :=
        DFunLike.congr_fun ((evalD (d,0)).comp z fiber).fderiv u
      _ = _ := hf.isSymmSndFDerivAt (by simp) (0,u) (d,0)
  have hcomplex : DifferentiableAt ℂ (fun w => fderiv ℝ K (s,w) (d,0)) z := by
    have hd := (smooth.comp z emb).differentiableAt (by simp)
    refine hol_of_real (q := fun w => fderiv ℝ K (s,w) (d,0)) hd ?_
    intro u
    rw [mixed (Complex.I • u), mixed u]
    let J : V →L[ℝ] V :=
      (Complex.I • ContinuousLinearMap.id ℂ V).restrictScalars ℝ
    have eq : (fun t => fderiv ℝ K (t,z) (0,Complex.I • u)) =ᶠ[𝓝 s]
        (fun t => J (fderiv ℝ K (t,z) (0,u))) := by
      filter_upwards [hb] with t ht
      have e (v : V) : fderiv ℝ K (t,z) (0,v) =
          fderiv ℂ (fun w => K (t,w)) z v := by
        have e₁ : fderiv ℝ (fun w => K (t,w)) z v = fderiv ℝ K (t,z) (0,v) :=
          DFunLike.congr_fun (((ht.1.differentiableAt (by simp)).hasFDerivAt.comp z
            (hasFDerivAt_prodMk_right (𝕜 := ℝ) t z)).fderiv) v
        have e₂ := DFunLike.congr_fun (ht.2.hasFDerivAt.restrictScalars ℝ).fderiv v
        exact e₁.symm.trans e₂
      change fderiv ℝ K (t,z) (0,Complex.I • u) =
        Complex.I • fderiv ℝ K (t,z) (0,u)
      rw [e (Complex.I • u), e u, map_smul]
    have hl := (evalD (0,Complex.I • u)).comp s base
    have hr := J.hasFDerivAt.comp s ((evalD (0,u)).comp s base)
    exact DFunLike.congr_fun (hl.unique (hr.congr_of_eventuallyEq eq)) d
  apply hcomplex.congr_of_eventuallyEq
  filter_upwards [hw] with w h'w
  exact partial_at h'w.1 d

lemma hol_scale {q : V → V} {z : V} (c : ℂ) (h : DifferentiableAt ℂ q z) :
    DifferentiableAt ℂ (fun w => c • q w) z :=
  (c • ContinuousLinearMap.id ℂ V).hasFDerivAt.differentiableAt.comp z h

lemma hol_sum {ι : Type*} (t : Finset ι) (q : ι → V → V) (z : V)
    (h : ∀ a ∈ t, DifferentiableAt ℂ (q a) z) :
    DifferentiableAt ℂ (fun w => ∑ a ∈ t, q a w) z := by
  classical
  revert h
  induction t using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.sum_empty]
    apply differentiableAt_const
  | insert a t ha ih =>
    intro h
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a t)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma weighted_read (r : ℝ) (v w : V) :
    (2 : ℂ)⁻¹ • (r • v + Complex.I • (r • w)) =
      (r : ℂ) • ((2 : ℂ)⁻¹ • (v + Complex.I • w)) := by
  rw [← real_scale r v, ← real_scale r w, smul_comm Complex.I (r : ℂ),
    ← smul_add, smul_comm ((2 : ℂ)⁻¹) (r : ℂ)]

end MixedDerivatives

end ProductCoordinates

open ProductCoordinates

variable {B V : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedSpace ℂ B] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V]
    {X : Type*} [TopologicalSpace X] [ChartedSpace (B × V) X]
    {S : Type*} [TopologicalSpace S] [ChartedSpace B S]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace V Y]
    [IsManifold 𝓘(ℝ,B) ∞ S]
    {f : X → S} {G : NzLean.DifferentialGeometry.Bundle214.ComplexFiberBundle
      (B := B) (V := V) (Y := Y) f} {ι : Type*}

namespace ProductCoordinates.Atlas

variable (A : Atlas G ι)

/-- Differentiation of the transition at a fixed input fiber coordinate.
The preferred base chart is used only for commuting the two derivatives. -/
lemma fixed_coordinate_derivative (b a : ι) (j i : Y) {s : S} {z : V}
    (hb : s ∈ A.U b) (ha : s ∈ A.U a) (hz : z ∈ (chartAt V i).target)
    (hy : A.transition b a s ((chartAt V i).symm z) ∈ (chartAt V j).source)
    (d : B) :
    DifferentiableAt ℂ (fun w => dr B V (fun r => A.changeIn b a j i r w) s d) z := by
  let c := chartAt B s
  let t := c s
  let R : B × V → X := fun p => fiberPoint V (A.e a) i (c.symm p.1) p.2
  let K : B × V → V := fun p => A.changeIn b a j i (c.symm p.1) p.2
  have hs : s ∈ c.source := mem_chart_source B s
  have ht : t ∈ c.target := c.map_source hs
  have he : c.symm t = s := c.left_inv hs
  have hc : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ c s :=
    (base_chart (B := B) s).contMDiffAt (c.open_source.mem_nhds hs)
  have hci : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ c.symm c.target :=
    inverse_base_chart (B := B) s
  have hk := hci.contMDiffAt (c.open_target.mem_nhds ht)
  have hta : c.symm t ∈ A.U a := by rw [he]; exact ha
  have htb : c.symm t ∈ A.U b := by rw [he]; exact hb
  have hR : ContMDiffAt 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ R (t,z) :=
    A.smooth_param a i hk hta hz
  have hproj : f (R (t,z)) ∈ A.U b := by
    change f (A.slice a ((chartAt V i).symm z) (c.symm t)) ∈ A.U b
    rw [A.slice_proj a hta]
    exact htb
  have hy' : (A.e b (R (t,z))).2 ∈ (chartAt V j).source := by
    change A.transition b a (c.symm t) ((chartAt V i).symm z) ∈ (chartAt V j).source
    rw [he]
    exact hy
  have h₁ : ContinuousAt (fun p : B × V => p.1) (t,z) := continuous_fst.continuousAt
  have h₂ : ContinuousAt (fun p : B × V => p.2) (t,z) := continuous_snd.continuousAt
  have h₃ : ContinuousAt (fun p : B × V => c.symm p.1) (t,z) :=
    hk.continuousAt.tendsto.comp h₁.tendsto
  have h₄ : ContinuousAt (fun p : B × V => (A.e b (R p)).2) (t,z) := by
    have hcont := ((A.e b).continuousAt (A.mem_source b hproj)).snd.comp hR.continuousAt
    exact hcont
  have hnear : ∀ᶠ p in 𝓝 (t,z), ContDiffAt ℝ ∞ K p ∧
      DifferentiableAt ℂ (fun w => K (p.1,w)) p.2 := by
    filter_upwards [enters h₁ c.open_target ht, enters h₂ (chartAt V i).open_target hz,
      enters h₃ (A.chart_spec a).open_base hta, enters h₃ (A.chart_spec b).open_base htb,
      enters h₄ (chartAt V j).open_source hy'] with p hp hpz hpa hpb hpy
    have hfp : f (R p) ∈ A.U b := by
      change f (A.slice a ((chartAt V i).symm p.2) (c.symm p.1)) ∈ A.U b
      rw [A.slice_proj a hpa]
      exact hpb
    exact ⟨A.smooth_read a i (hci.contMDiffAt (c.open_target.mem_nhds hp)) hpa hpz
        (A.smooth_coord b j hfp hpy),
      A.transition_holomorphic b a j i hpb hpa hpz hpy⟩
  have hd := holomorphic_parameter_derivative hnear (dr B B c s d)
  apply hd.congr_of_eventuallyEq
  have hline : ContDiffAt ℝ ∞ (fun w : V => (t,w)) z :=
    contDiffAt_const.prodMk contDiffAt_id
  filter_upwards [pull_near hline.continuousAt hnear] with w hw
  have hparam : ContDiffAt ℝ ∞ (fun u : B => (u,w)) t :=
    contDiffAt_id.prodMk contDiffAt_const
  have hcomp := hw.1.comp t hparam
  have hq : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,V) ∞ (fun u : B => K (u,w)) t :=
    contMDiffAt_iff_contDiffAt.mpr hcomp
  have eq : (fun r : S => A.changeIn b a j i r w) =ᶠ[𝓝 s]
      ((fun u : B => K (u,w)) ∘ c) := by
    filter_upwards [c.open_source.mem_nhds hs] with r hr
    change A.changeIn b a j i r w = A.changeIn b a j i (c.symm (c r)) w
    rw [c.left_inv hr]
  exact (dr_congr (F := V) eq d).trans
    ((dr_comp hq hc d).trans (dr_model (fun u : B => K (u,w)) t (dr B B c s d)))

/-- The inverse transition is evaluated at s before differentiating in r.
Its fiber coordinate is therefore held fixed throughout this derivative. -/
def realTerm (b a : ι) (j : Y) (s : S) (d : B) (z : V) : V :=
  dr B V (fun r => chartAt V j
    (A.transition b a r (A.transition a b s ((chartAt V j).symm z)))) s d

lemma real_term_holomorphic (b a : ι) (j : Y) {s : S} {z : V}
    (hb : s ∈ A.U b) (ha : s ∈ A.U a) (hz : z ∈ (chartAt V j).target) (d : B) :
    DifferentiableAt ℂ (A.realTerm b a j s d) z := by
  let i := A.transition a b s ((chartAt V j).symm z)
  let h := A.changeIn a b i j s
  have hi : i ∈ (chartAt V i).source := mem_chart_source V i
  have hin : h z ∈ (chartAt V i).target := (chartAt V i).map_source hi
  have he : (chartAt V i).symm (h z) = i := (chartAt V i).left_inv hi
  have hback : A.transition b a s i = (chartAt V j).symm z :=
    A.transition_symm b a hb ha _
  have hout : A.transition b a s ((chartAt V i).symm (h z)) ∈ (chartAt V j).source := by
    rw [he,hback]
    exact (chartAt V j).map_target hz
  have hd : DifferentiableAt ℂ h z := A.transition_holomorphic a b i j ha hb hz hi
  have hcomp := (A.fixed_coordinate_derivative b a j i hb ha hin hout d).comp z hd
  have hx : f (fiberPoint V (A.e b) j s z) ∈ A.U a := by
    change f (A.slice b ((chartAt V j).symm z) s) ∈ A.U a
    rw [A.slice_proj b hb]
    exact ha
  have hy : ContinuousAt (fun w => A.transition a b s ((chartAt V j).symm w)) z := by
    have hcont := ((A.e a).continuousAt (A.mem_source a hx)).snd.comp
      (A.smooth_point b j hb hz).continuousAt
    exact hcont
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [enters hy (chartAt V i).open_source hi] with w hw
  change dr B V (fun r => chartAt V j
      (A.transition b a r (A.transition a b s ((chartAt V j).symm w)))) s d =
    dr B V (fun r => chartAt V j (A.transition b a r
      ((chartAt V i).symm (chartAt V i (A.transition a b s ((chartAt V j).symm w)))))) s d
  rw [(chartAt V i).left_inv hw]

/-- The vector of holomorphic-coordinate components of D g_ba at g_ab.
For incl10 the two real derivatives enter with a minus sign in the
Wirtinger formula. For incl01 they enter with a plus sign. -/
def transitionTerm (b a : ι) (j : Y) (s : S) (D : CVec B) (z : V) : V :=
  readCoord (dr B V (fun r => chartAt V j
    (A.transition b a r (A.transition a b s ((chartAt V j).symm z)))) s) D

lemma term_holomorphic (b a : ι) (j : Y) {s : S} {z : V}
    (hb : s ∈ A.U b) (ha : s ∈ A.U a) (hz : z ∈ (chartAt V j).target)
    (D : CVec B) : DifferentiableAt ℂ (A.transitionTerm b a j s D) z := by
  have hr := A.real_term_holomorphic b a j hb ha hz (vr D)
  have hi := A.real_term_holomorphic b a j hb ha hz (vi D)
  exact hol_scale ((2 : ℂ)⁻¹) (hr.add (hol_scale Complex.I hi))

end ProductCoordinates.Atlas

namespace ProductCoordinates.Partition

variable {A : Atlas G ι} (P : Partition A)

/-- Apply the actual coordinate differential to the averaged tangent. -/
def coefficient (b : ι) (j : Y) (s : S) (D : CVec B) (z : V) : V :=
  let x := fiberPoint V (A.e b) j s z
  readCoord (dr (B × V) V (fiberCoordinate V (A.e b) j) x) (P.lift x D)

lemma read_sum (x : X) (D : CVec B) {q : X → V}
    (hq : ContMDiffAt 𝓘(ℝ,B × V) 𝓘(ℝ,V) ∞ q x) :
    readCoord (dr (B × V) V q x) (P.lift x D) =
      ∑ a ∈ P.active (f x), (P.weight a (f x) : ℂ) •
        readCoord (dr B V (q ∘ A.slice a (A.e a x).2) (f x)) D := by
  have ht : P.active (f x) ⊆ P.active (f x) := by intro a ha; exact ha
  let T : RealT B V x →ₗ[ℝ] V := dr (B × V) V q x
  have hT (a : ι) (ha : a ∈ P.active (f x)) (v : B) :
      T (A.horizontal a x v) = dr B V (q ∘ A.slice a (A.e a x).2) (f x) v :=
    A.read_horizontal a (P.in_domain ha) hq v
  change (2 : ℂ)⁻¹ • (T (P.mean x (vr D)) +
    Complex.I • T (P.mean x (vi D))) = _
  rw [P.eval_sum x T (vr D) (P.active (f x)) ht,
    P.eval_sum x T (vi D) (P.active (f x)) ht,
    Finset.smul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [hT a ha (vr D), hT a ha (vi D)]
  exact weighted_read (P.weight a (f x)) _ _

lemma coefficient_formula (b : ι) (j : Y) {s : S} (hb : s ∈ A.U b)
    (D : CVec B) {z : V} (hz : z ∈ (chartAt V j).target) :
    P.coefficient b j s D z = ∑ a ∈ P.active s,
      (P.weight a s : ℂ) • A.transitionTerm b a j s D z := by
  let x := fiberPoint V (A.e b) j s z
  have hx : f x = s := A.slice_proj b hb ((chartAt V j).symm z)
  have hs : f x ∈ A.U b := by rw [hx]; exact hb
  have hy : (A.e b x).2 ∈ (chartAt V j).source := by
    change (A.e b (A.slice b ((chartAt V j).symm z) s)).2 ∈ (chartAt V j).source
    rw [A.slice_value b hb]
    exact (chartAt V j).map_target hz
  have h := P.read_sum x D (A.smooth_coord b j hs hy)
  rw [hx] at h
  exact h

lemma coefficient_holomorphic (b : ι) (j : Y) {s : S} (hb : s ∈ A.U b)
    (D : CVec B) {z : V} (hz : z ∈ (chartAt V j).target) :
    DifferentiableAt ℂ (P.coefficient b j s D) z := by
  let W : ι → V → V := fun a w => (P.weight a s : ℂ) • A.transitionTerm b a j s D w
  have hW (a : ι) (ha : a ∈ P.active s) : DifferentiableAt ℂ (W a) z :=
    hol_scale (P.weight a s : ℂ) (A.term_holomorphic b a j hb (P.in_domain ha) hz D)
  apply (hol_sum (P.active s) W z hW).congr_of_eventuallyEq
  filter_upwards [(chartAt V j).open_target.mem_nhds hz] with w hw
  exact P.coefficient_formula b j hb D hw

end ProductCoordinates.Partition

/-- The averaged product horizontal lift is a smooth complex-linear splitting.
Its vertical holomorphic-coordinate vector and every scalar component
satisfy the transition-derivative formula and are holomorphic along each
fiber. The assertion for arbitrary complexified base directions includes
both types of coordinate direction. Indices with zero weight are omitted
from the displayed finite sum. -/
theorem averagedProductLift [ConnectedSpace S] [IsManifold 𝓘(ℂ,B) ∞ S]
    [IsManifold 𝓘(ℂ,V) ∞ Y] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [IsScalarTower ℝ ℂ B] (A : Atlas G ι) (P : Partition A) :
    SmoothInCharts f P.lift ∧
    (∀ (x : X) (D : CVec B), cMap (proj G x) (P.lift x D) = D) ∧
    (∀ (x : X) (D : CVec B), P.lift x D =
      ∑ a ∈ P.active (f x), (P.weight a (f x) : ℂ) • cMap (A.horizontal a x) D) ∧
    (∀ (a : ι) (x : X), f x ∉ A.U a → ∀ᶠ y in 𝓝 x, ∀ D : CVec B,
      (P.weight a (f y) : ℂ) • cMap (A.horizontal a y) D = 0) ∧
    (∀ (s : S) (a : ι), a ∈ P.active s ↔ s ∈ A.U a ∧ P.weight a s ≠ 0) ∧
    ∀ (b : ι) (j : Y) (s : S), s ∈ A.U b → ∀ D : CVec B,
      (∀ z ∈ (chartAt V j).target, P.coefficient b j s D z =
        ∑ a ∈ P.active s, (P.weight a s : ℂ) • A.transitionTerm b a j s D z) ∧
      DifferentiableOn ℂ (P.coefficient b j s D) (chartAt V j).target ∧
      ∀ α : V →L[ℂ] ℂ,
        (∀ z ∈ (chartAt V j).target, α (P.coefficient b j s D z) =
          ∑ a ∈ P.active s, (P.weight a s : ℂ) • α (A.transitionTerm b a j s D z)) ∧
        DifferentiableOn ℂ (fun z => α (P.coefficient b j s D z)) (chartAt V j).target := by
  refine ⟨P.smooth_lift, P.splitting, P.lift_sum, P.zero_near, ?_, ?_⟩
  · intro s a
    exact ⟨fun h => ⟨P.in_domain h, (P.mem_active s a).mp h⟩,
      fun h => (P.mem_active s a).mpr h.2⟩
  · intro b j s hb D
    refine ⟨fun z hz => P.coefficient_formula b j hb D hz, ?_, ?_⟩
    · intro z hz
      exact (P.coefficient_holomorphic b j hb D hz).differentiableWithinAt
    · intro α
      constructor
      · intro z hz
        rw [P.coefficient_formula b j hb D hz, map_sum]
        apply Finset.sum_congr rfl
        intro a _
        exact map_smul α _ _
      · intro z hz
        exact (α.hasFDerivAt.differentiableAt.comp z
          (P.coefficient_holomorphic b j hb D hz)).differentiableWithinAt

end ComplexFiberBundle.Geometry.HolomorphicConnections
end
