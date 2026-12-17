import ComplexFiberBundle.Cohomology.KodairaSpencer.VanishingKodairaSpencerClass
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Tactic.Abel

noncomputable section

open Complex Filter
open scoped Manifold ContDiff Topology ComplexConjugate BigOperators
open NzLean.ComplexGeometry.FiberKS223

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

namespace NzLean.ComplexGeometry.FiberDerivativeTransitionLaw

/-
Li–Sheng, arXiv:2602.13838v3, §2, Connections, proof of Lemma 2.9,
line 535. We use the adapted charts and full horizontal lifts of
FiberKS223. The calculation proves the coordinate transformation
of the barred fiber derivative before imposing its vanishing.
-/

abbrev Vec (d : ℕ) := Fin d → ℂ
abbrev Coord (m n : ℕ) := Vec m × Vec n

variable {m n : ℕ}

def axis {d : ℕ} (i : Fin d) : Vec d := fun k => if i = k then 1 else 0

/-- The antilinear part of the real differential. Evaluation on (0,eβ)
means differentiation in the barred fiber coordinate with fixed base. -/
def barD (F : Coord m n → Vec n) (p : Coord m n) : Coord m n →L[ℝ] Vec n :=
  let D := fderiv ℝ F p
  (2 : ℂ)⁻¹ • (D + I • (D.comp (I • ContinuousLinearMap.id ℝ (Coord m n))))

private theorem barD_apply (F : Coord m n → Vec n) (p v : Coord m n) :
    barD F p v = (2 : ℂ)⁻¹ • (fderiv ℝ F p v + I • fderiv ℝ F p (I • v)) := rfl

private theorem verticalI (w : Vec n) :
    I • ((0,w) : Coord m n) = (0,I • w) := by
  change (I • (0 : Vec m), I • w) = _
  rw [smul_zero]

private theorem twiceI {E : Type} [AddCommGroup E] [Module ℂ E] (v : E) :
    I • (I • v) = -v := by
  rw [smul_smul, Complex.I_mul_I, neg_one_smul]

private theorem barD_I (F : Coord m n → Vec n) (p v : Coord m n) :
    barD F p (I • v) = (-I) • barD F p v := by
  rw [barD_apply, barD_apply, twiceI, map_neg, smul_neg,
    smul_comm (-I) ((2 : ℂ)⁻¹), neg_smul, smul_add I, twiceI]
  congr 1
  abel

private theorem axis_sum {d : ℕ} (v : Vec d) :
    (∑ i : Fin d, v i • axis i) = v := by
  funext k
  simp [Finset.sum_apply, axis, Pi.smul_apply, smul_eq_mul, mul_ite]

private theorem real_smul_vec {d : ℕ} (r : ℝ) (v : Vec d) :
    (r : ℂ) • v = r • v :=
  IsScalarTower.algebraMap_smul ℂ r v

private theorem anti_sum (T : Vec m →L[ℝ] Vec n)
    (hI : ∀ v, T (I • v) = (-I) • T v) (u : Vec m) :
    T u = ∑ k : Fin m, conj (u k) • T (axis k) := by
  have hc (a : ℂ) : conj a = (a.re : ℂ) + (a.im : ℂ) * (-I) := by
    calc
      _ = conj ((a.re : ℂ) + (a.im : ℂ) * I) := by rw [Complex.re_add_im]
      _ = _ := by
        rw [map_add, map_mul]
        simp
  have hs (a : ℂ) (v : Vec m) : T (a • v) = conj a • T v := by
    have hv : a • v = a.re • v + a.im • (I • v) := by
      rw [← real_smul_vec, ← real_smul_vec, ← mul_smul, ← add_smul,
        Complex.re_add_im]
    rw [hv, map_add, map_smul T a.re, map_smul T a.im, hI, hc,
      add_smul, mul_smul, real_smul_vec, real_smul_vec]
  calc
    T u = T (∑ k : Fin m, u k • axis k) := by rw [axis_sum]
    _ = _ := by
      rw [map_sum]
      exact Finset.sum_congr rfl (fun k _ => hs (u k) (axis k))

private theorem fiber_sum (F : Coord m n → Vec n) (p : Coord m n) (w : Vec n) :
    barD F p (0,w) =
      ∑ δ : Fin n, conj (w δ) • barD F p (0,axis δ) := by
  let T : Vec n →L[ℝ] Vec n :=
    (barD F p).comp ((0 : Vec n →L[ℝ] Vec m).prod (ContinuousLinearMap.id ℝ (Vec n)))
  have hI (v : Vec n) : T (I • v) = (-I) • T v := by
    change barD F p (0,I • v) = (-I) • barD F p (0,v)
    rw [← verticalI, barD_I]
  exact anti_sum T hI w

private theorem constD {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (p : E) (c : W) :
    HasFDerivAt (fun _ : E => c) (0 : E →L[ℝ] W) p :=
  hasFDerivAt_const _ _

private theorem evalD {E U W : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {T : E → (U →L[ℝ] W)} {p : E} (h : DifferentiableAt ℝ T p) (v : U) (r : E) :
    fderiv ℝ (fun q => T q v) p r = fderiv ℝ T p r v := by
  have hd := h.hasFDerivAt.clm_apply (constD p v)
  simpa using congrArg (fun D : E →L[ℝ] W => D r) hd.fderiv

/-- Differentiate an identity between evaluations on two fixed vectors. -/
private theorem evalRelation {E U W : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W]
    {T : E → (U →L[ℝ] W)} {p : E} (h : DifferentiableAt ℝ T p)
    (c : ℂ) (u v : U) (he : ∀ᶠ q in 𝓝 p, T q v = c • T q u) (r : E) :
    fderiv ℝ T p r v = c • fderiv ℝ T p r u := by
  have h₁ := h.hasFDerivAt.clm_apply (constD p v)
  have h₂ := (h.hasFDerivAt.clm_apply (constD p u)).const_smul c
  have eq := h₁.unique (h₂.congr_of_eventuallyEq he)
  simpa using congrArg (fun D : E →L[ℝ] W => D r) eq

private theorem base_sum (G : Coord m n → (Vec m →L[ℝ] Vec n))
    (p : Coord m n) (hg : DifferentiableAt ℝ G p)
    (hi : ∀ᶠ q in 𝓝 p, ∀ v : Vec m, G q (I • v) = (-I) • G q v)
    (u : Vec m) (w : Vec n) :
    barD (fun q => G q u) p (0,w) =
      ∑ k : Fin m, conj (u k) • barD (fun q => G q (axis k)) p (0,w) := by
  let D := fderiv ℝ G p
  let T : Vec m →L[ℝ] Vec n :=
    (2 : ℂ)⁻¹ • (D (0,w) + I • D (0,I • w))
  have he (v : Vec m) : barD (fun q => G q v) p (0,w) = T v := by
    rw [barD_apply, verticalI, evalD hg, evalD hg] <;> rfl
  have hT (v : Vec m) : T (I • v) = (-I) • T v := by
    have hc (r : Coord m n) : D r (I • v) = (-I) • D r v :=
      evalRelation hg (-I) v (I • v) (hi.mono (fun _ hq => hq v)) r
    change (2 : ℂ)⁻¹ • (D (0,w) (I • v) + I • D (0,I • w) (I • v)) =
      (-I) • ((2 : ℂ)⁻¹ • (D (0,w) v + I • D (0,I • w) v))
    rw [hc, hc, smul_comm (-I) ((2 : ℂ)⁻¹), smul_add (-I), smul_comm (-I) I]
  simp only [he]
  exact anti_sum T hT u

private theorem linear_sum (L : Vec n →ₗ[ℂ] Vec n) (v : Vec n) (γ : Fin n) :
    L v γ = ∑ α : Fin n, L (axis α) γ * v α := by
  calc
    L v γ = L (∑ α : Fin n, v α • axis α) γ := by rw [axis_sum]
    _ = _ := by
      rw [map_sum, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro α _
      rw [map_smul L, Pi.smul_apply, smul_eq_mul, mul_comm]

private theorem expand_derivative (G : Coord m n → (Vec m →L[ℝ] Vec n))
    (p : Coord m n) (hg : DifferentiableAt ℝ G p)
    (hi : ∀ᶠ q in 𝓝 p, ∀ v : Vec m, G q (I • v) = (-I) • G q v)
    (u : Vec m) (w : Vec n) (L : Vec n →ₗ[ℂ] Vec n) (γ : Fin n) :
    L (barD (fun q => G q u) p (0,w)) γ =
      ∑ k : Fin m, ∑ α : Fin n, ∑ δ : Fin n,
        conj (u k) * L (axis α) γ * conj (w δ) *
          barD (fun q => G q (axis k)) p (0,axis δ) α := by
  rw [base_sum G p hg hi u w, map_sum]
  simp only [map_smul L, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [linear_sum L, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro α _
  rw [fiber_sum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- The affine expression obtained by applying the horizontal lift to z'.
The first term is the barred base derivative of the transition. -/
private def affineValue (T : Coord m n → Coord m n) (g : Coord m n → Vec n)
    (u : Vec m) (p : Coord m n) : Vec n :=
  (2 : ℂ)⁻¹ • ((fderiv ℝ T p (u,0)).2 -
    I • (fderiv ℝ T p ((-I) • u,0)).2) + (fderiv ℝ T p (0,g p)).2

/-- Symmetry of the second differential moves the vertical direction
into the slot where the fiberwise Cauchy–Riemann identity applies.
Consequently the second derivative terms vanish in the barred projection. -/
private theorem affine_bar (T : Coord m n → Coord m n) (g : Coord m n → Vec n)
    (u : Vec m) (p : Coord m n) (L : Vec n →ₗ[ℂ] Vec n)
    (ht : ContDiffAt ℝ 2 T p)
    (hL : ∀ z : Vec n, fderiv ℝ T p (0,z) = (0,L z))
    (hc : ∀ᶠ q in 𝓝 p, ∀ w : Vec n,
      fderiv ℝ T q (0,I • w) = I • fderiv ℝ T q (0,w))
    (hg : DifferentiableAt ℝ g p) :
    DifferentiableAt ℝ (affineValue T g u) p ∧
      ∀ w : Vec n, barD (affineValue T g u) p (0,w) = L (barD g p (0,w)) := by
  let D := fderiv ℝ T
  let J := fderiv ℝ D p
  have hD : DifferentiableAt ℝ D p := by
    have hd : ContDiffAt ℝ 1 D p := ht.fderiv_right (by decide)
    exact hd.differentiableAt (by simp)
  have hs : ∀ r t : Coord m n, J r t = J t r :=
    ht.isSymmSndFDerivAt (by simp)
  have hi (w : Vec n) (r : Coord m n) :
      (J (0,I • w) r).2 = I • (J (0,w) r).2 := by
    rw [hs (0,I • w) r, hs (0,w) r]
    have h : J r (0,I • w) = I • J r (0,w) :=
      evalRelation hD I (0,w) (0,I • w) (hc.mono (fun _ hq => hq w)) r
    exact congrArg Prod.snd h
  have hA := (hD.hasFDerivAt.clm_apply (constD p ((u,0) : Coord m n))).snd
  have hB := (hD.hasFDerivAt.clm_apply
    (constD p (((-I) • u,0) : Coord m n))).snd
  have hC := (hD.hasFDerivAt.clm_apply
    ((constD p (0 : Vec m)).prodMk hg.hasFDerivAt)).snd
  have hK := ((hA.sub (hB.const_smul I)).const_smul ((2 : ℂ)⁻¹)).add hC
  refine ⟨hK.differentiableAt, ?_⟩
  let err : Vec n → Vec n := fun w =>
    (2 : ℂ)⁻¹ • ((J (0,w) (u,0)).2 - I • (J (0,w) ((-I) • u,0)).2) +
      (J (0,w) (0,g p)).2
  have he (w : Vec n) : err (I • w) = I • err w := by
    dsimp only [err]
    rw [hi, hi, hi, smul_add I, smul_comm I ((2 : ℂ)⁻¹), smul_sub I]
  have hd (w : Vec n) : fderiv ℝ (affineValue T g u) p (0,w) =
      err w + L (fderiv ℝ g p (0,w)) := by
    refine (congrArg (fun d : Coord m n →L[ℝ] Vec n => d (0,w)) hK.fderiv).trans ?_
    simp [err, J, D, hL, add_assoc, add_left_comm, add_comm]
  intro w
  rw [barD_apply, barD_apply, verticalI, hd, hd, he, smul_add I, twiceI,
    map_smul L, map_add L, map_smul L]
  congr 1
  abel

private theorem sliceD (s : Vec m) (z : Vec n) :
    HasFDerivAt (fun w : Vec n => (s,w))
      ((0 : Vec n →L[ℝ] Vec m).prod (ContinuousLinearMap.id ℝ (Vec n))) z :=
  (constD z s).prodMk (hasFDerivAt_id z)

/-- Chain rule on the fixed primed base slice. M is the vertical block
of the inverse chart differential. -/
private theorem slice_chain (F K : Coord m n → Vec n) (R : Coord m n → Coord m n)
    (p q : Coord m n) (M : Vec n →ₗ[ℂ] Vec n)
    (hr : R q = p) (hf : DifferentiableAt ℝ F q) (hk : DifferentiableAt ℝ K p)
    (hd : DifferentiableAt ℝ R q)
    (hm : ∀ v : Vec n, fderiv ℝ R q (0,v) = (0,M v))
    (he : (fun z => F (q.1,z)) =ᶠ[𝓝 q.2] (fun z => K (R (q.1,z))))
    (w : Vec n) :
    barD F q (0,w) = barD K p (0,M w) := by
  subst p
  have hi := sliceD q.1 q.2
  have h₁ := hf.hasFDerivAt.comp q.2 hi
  have h₂ := (hk.hasFDerivAt.comp q hd.hasFDerivAt).comp q.2 hi
  have eq := h₁.unique (h₂.congr_of_eventuallyEq he)
  have hv (v : Vec n) : fderiv ℝ F q (0,v) = fderiv ℝ K (R q) (0,M v) := by
    simpa [hm] using congrArg (fun d : Vec n →L[ℝ] Vec n => d v) eq
  rw [barD_apply, barD_apply, verticalI, verticalI, hv, hv, map_smul M]

variable {X S ι : Type} [TopologicalSpace X] [TopologicalSpace S]
  [ChartedSpace (Vec m) S] [IsManifold 𝓘(ℂ,Vec m) 1 S] {f : X → S}

variable (A : Charts (B := Vec m) (V := Vec n) f ι)

private theorem near_overlap (a b : ι) (x : X)
    (ha : x ∈ (A.chart a).source) (hb : x ∈ (A.chart b).source) :
    ∀ᶠ p in 𝓝 (A.chart a x), p ∈ (A.chart a).target ∧
      (A.chart a).symm p ∈ (A.chart b).source := by
  have ht := (A.chart a).map_source ha
  have hy : (A.chart a).symm (A.chart a x) ∈ (A.chart b).source := by
    rw [(A.chart a).left_inv ha]
    exact hb
  have hn : ∀ᶠ p in 𝓝 (A.chart a x), (A.chart a).symm p ∈ (A.chart b).source :=
    ((A.chart a).symm.continuousAt ht).eventually
      ((A.chart b).open_source.mem_nhds hy)
  filter_upwards [(A.chart a).open_target.mem_nhds ht, hn] with p hp hq
  exact ⟨hp,hq⟩

private theorem vertical_linear (a b : ι) (x : X)
    (ha : x ∈ (A.chart a).source) (hb : x ∈ (A.chart b).source) :
    ∃ L : Vec n →ₗ[ℂ] Vec n, ∀ z : Vec n,
      changeD A.chart a b x (0,z) = (0,L z) := by
  obtain ⟨L,hL⟩ := A.vertical a b x ha hb
  refine ⟨{ toFun := fun z => L z
            map_add' := fun z w => map_add L z w
            map_smul' := fun c z => map_smul L c z }, ?_⟩
  exact hL

private theorem overlap_CR (a b : ι) (x : X)
    (ha : x ∈ (A.chart a).source) (hb : x ∈ (A.chart b).source) :
    ∀ᶠ p in 𝓝 (A.chart a x), ∀ w : Vec n,
      fderiv ℝ (transition A.chart b a) p (0,I • w) =
        I • fderiv ℝ (transition A.chart b a) p (0,w) := by
  filter_upwards [near_overlap A a b x ha hb] with p hp
  obtain ⟨L,hL⟩ := vertical_linear A b a ((A.chart a).symm p) hp.2
    ((A.chart a).map_target hp.1)
  unfold changeD at hL
  rw [(A.chart a).right_inv hp.1] at hL
  intro w
  rw [hL, hL, map_smul L, verticalI]

private theorem gamma_diff (H : A.Connection .zeroOne) (a : ι) (x : X)
    (ha : x ∈ (A.chart a).source) :
    DifferentiableAt ℝ (H.gamma a) (A.chart a x) :=
  ((H.smooth a).1.contDiffAt
    ((A.chart a).open_target.mem_nhds ((A.chart a).map_source ha))).differentiableAt
      (by simp)

/-- Project agreement of the actual lifts to the base. The vertical
part does not contribute to the base Jacobian. -/
private theorem base_change (H : A.Connection .zeroOne) (a b : ι) (x : X)
    (ha : x ∈ (A.chart a).source) (hb : x ∈ (A.chart b).source)
    (v : TangentSpace 𝓘(ℂ,Vec m) (f x)) :
    (changeD A.chart a b x (A.baseVector b (f x) v,0)).1 =
      A.baseVector a (f x) v := by
  obtain ⟨t,ht⟩ := (fiber_val_iff f (f x) x).mpr rfl
  have h := H.agree (f x) a b t (by rwa [ht]) (by rwa [ht]) v
  have e := congrArg (fun r : Coord m n × Coord m n => r.1.1) h
  let u := A.baseVector b (f x) v
  let z := A.entry H.gamma (f x) b t v + A.entry H.barGamma (f x) b t v
  change (changeD A.chart a b t.val (u,z)).1 = A.baseVector a (f x) v at e
  have hsplit : (u,z) = ((u,0) + (0,z) : Coord m n) := by
    exact Prod.ext (add_zero u).symm (zero_add z).symm
  obtain ⟨L,hL⟩ := vertical_linear A a b x ha hb
  rw [ht, hsplit, map_add, hL] at e
  change (changeD A.chart a b x (u,0)).1 + 0 = A.baseVector a (f x) v at e
  rw [add_zero] at e
  exact e

/-- Restrict the imported horizontal-lift transformation law to the
primed fiber slice. Adaptedness ensures that the same base tangent v
is used throughout the slice. -/
private theorem affine_germ (H : A.Connection .zeroOne) (a b : ι) (x : X)
    (ha : x ∈ (A.chart a).source) (hb : x ∈ (A.chart b).source)
    (v : TangentSpace 𝓘(ℂ,Vec m) (f x)) :
    (fun z : Vec n => H.gamma b ((A.chart b x).1,z) (A.baseVector b (f x) v))
      =ᶠ[𝓝 (A.chart b x).2]
    (fun z => affineValue (transition A.chart b a)
      (fun q => H.gamma a q (A.baseVector a (f x) v)) (A.baseVector a (f x) v)
      (transition A.chart a b ((A.chart b x).1,z))) := by
  let p := A.chart b x
  have hn : ∀ᶠ z in 𝓝 p.2, (p.1,z) ∈ (A.chart b).target ∧
      (A.chart b).symm (p.1,z) ∈ (A.chart a).source :=
    (sliceD p.1 p.2).continuousAt.eventually (near_overlap A b a x hb ha)
  filter_upwards [hn] with z hz
  let y := (A.chart b).symm (p.1,z)
  have hya : y ∈ (A.chart a).source := hz.2
  have hyb : y ∈ (A.chart b).source := (A.chart b).map_target hz.1
  have hcy : A.chart b y = (p.1,z) := (A.chart b).right_inv hz.1
  have hfy : f y = f x := by
    apply (A.base b).injOn (A.over b y hyb).1 (A.over b x hb).1
    exact (A.over b y hyb).2.symm.trans
      ((congrArg Prod.fst hcy).trans (A.over b x hb).2)
  obtain ⟨t,ht⟩ := (fiber_val_iff f (f x) y).mpr hfy
  have h := A.gamma_change H (f x) b a t (by rwa [ht]) (by rwa [ht]) v
  have hp : A.base a (f x) = (A.chart a y).1 := by
    rw [(A.over a y hya).2, hfy]
  unfold Charts.entry Charts.shift at h
  rw [ht, hp, ← (A.over b x hb).2, hcy] at h
  exact h

/-- Li–Sheng, Lemma 2.9, coordinate-independence calculation.
Chart a is unprimed and b is primed. The three Jacobian factors are
the conjugate inverse base Jacobian, the forward fiber Jacobian and
the conjugate inverse fiber Jacobian, respectively. All are evaluated
on coordinate axes using the actual chart differentials. -/
theorem transform (H : A.Connection .zeroOne) (a b : ι) (x : X)
    (ha : x ∈ (A.chart a).source) (hb : x ∈ (A.chart b).source)
    (β γ : Fin n) (j : Fin m) :
    barD (fun q => H.gamma b q (axis j)) (A.chart b x) (0,axis β) γ =
      ∑ k : Fin m, ∑ α : Fin n, ∑ δ : Fin n,
        conj ((changeD A.chart a b x (axis j,0)).1 k) *
        (changeD A.chart b a x (0,axis α)).2 γ *
        conj ((changeD A.chart a b x (0,axis β)).2 δ) *
        barD (fun p => H.gamma a p (axis k)) (A.chart a x) (0,axis δ) α := by
  have hol : (A.base b).MDifferentiable 𝓘(ℂ,Vec m) 𝓘(ℂ,Vec m) :=
    ⟨(A.baseHol b).1, (A.baseHol b).2⟩
  obtain ⟨v,hv⟩ := (hol.mfderiv_bijective (A.over b x hb).1).2 (axis j)
  change A.baseVector b (f x) v = axis j at hv
  let u := A.baseVector a (f x) v
  have hu : (changeD A.chart a b x (axis j,0)).1 = u := by
    rw [← hv]
    exact base_change A H a b x ha hb v
  obtain ⟨L,hL⟩ := vertical_linear A b a x hb ha
  obtain ⟨M,hM⟩ := vertical_linear A a b x ha hb
  have hG := gamma_diff A H a x ha
  have hg : DifferentiableAt ℝ (fun p => H.gamma a p u) (A.chart a x) :=
    (hG.hasFDerivAt.clm_apply (constD (A.chart a x) u)).differentiableAt
  have hf : DifferentiableAt ℝ (fun q => H.gamma b q (axis j)) (A.chart b x) :=
    ((gamma_diff A H b x hb).hasFDerivAt.clm_apply
      (constD (A.chart b x) (axis j))).differentiableAt
  have hi : ∀ᶠ p in 𝓝 (A.chart a x), ∀ t : Vec m,
      H.gamma a p (I • t) = (-I) • H.gamma a p t := by
    filter_upwards [(A.chart a).open_target.mem_nhds ((A.chart a).map_source ha)]
      with p hp
    intro t
    exact (H.linearity a p hp t).1
  have he := affine_germ A H a b x ha hb v
  rw [hv] at he
  obtain ⟨hk,hdk⟩ := affine_bar (transition A.chart b a) (fun p => H.gamma a p u)
    u (A.chart a x) L ((A.smooth b a x hb ha).of_le (by simp)) hL
    (overlap_CR A a b x ha hb) hg
  have hr : transition A.chart a b (A.chart b x) = A.chart a x := by
    unfold transition
    rw [(A.chart b).left_inv hb]
  have hchain := slice_chain (fun q => H.gamma b q (axis j))
    (affineValue (transition A.chart b a) (fun p => H.gamma a p u) u)
    (transition A.chart a b) (A.chart a x) (A.chart b x) M hr hf hk
    ((A.smooth a b x ha hb).differentiableAt (by simp)) hM he (axis β)
  rw [hchain, hdk]
  simp only [hu, hL, hM]
  exact expand_derivative (H.gamma a) (A.chart a x) hG hi u (M (axis β)) L γ

end NzLean.ComplexGeometry.FiberDerivativeTransitionLaw

end