import ComplexFiberBundle.Geometry.ChernConnections.DescendedCurvatureFormula
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Abel

noncomputable section

open Filter
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry.RelativeSymplectic (Form)
open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.RelativelyKahlerFibrations.BasicHamiltonianCoupling
open NzLean.RelativelyKahlerFibrations.DescendedCurvatureFormula

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace NzLean.RelativelyKahlerFibrations.ChernCouplingTypeOneOne

/- Li–Sheng, arXiv 2602.13838v3, §4, Proposition 4.24, proof at line 1767.
The real tangent vectors below are expressed in the tangent models used by
Lemma426. The complex principal connection C and its real restriction A
represent the Chern connection and A_K. We derive the curvature identity
from complex linearity and the real form of the Lie algebra. -/

section Calculus

variable {T U M L : Type}
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup L] [NormedSpace ℝ L]

private theorem chainReal {x : T} {f : T → U} {g : U → M}
    {a : T →L[ℝ] U} {b : U →L[ℝ] M}
    (hf : HasFDerivAt f a x) (hg : HasFDerivAt g b (f x)) :
    HasFDerivAt (g ∘ f) (b.comp a) x :=
  hg.comp x hf

private theorem constReal (x : T) (u : U) :
    HasFDerivAt (fun _ : T => u) (0 : T →L[ℝ] U) x := by
  apply hasFDerivAt_const

private theorem fixSecond {x : T} {u : U} {g : T × U → M}
    (hg : DifferentiableAt ℝ g (x,u)) :
    DifferentiableAt ℝ (fun t => g (t,u)) x :=
  (chainReal ((ContinuousLinearMap.id ℝ T).hasFDerivAt.prodMk
    (constReal x u)) hg.hasFDerivAt).differentiableAt

variable [NormedSpace ℂ U] [IsScalarTower ℝ ℂ U]
  [NormedSpace ℂ M] [IsScalarTower ℝ ℂ M]

private def altDerivative (g : U → U →L[ℂ] M) (x v w : U) : M :=
  fderiv ℝ (fun t => g t w) x v - fderiv ℝ (fun t => g t v) x w

/-- The exterior derivative of a complex-linear one-form has zero
antiholomorphic two-form component. -/
private theorem rotateDerivative (g : U → U →L[ℂ] M) (x : U)
    (hg : ∀ s : U, DifferentiableAt ℝ (fun z : U × U => g z.1 z.2) (x,s))
    (v w : U) :
    altDerivative g x (Complex.I • v) (Complex.I • w) - altDerivative g x v w =
      Complex.I • (altDerivative g x (Complex.I • v) w +
        altDerivative g x v (Complex.I • w)) := by
  have scalar (s r : U) :
      fderiv ℝ (fun t => g t (Complex.I • s)) x r =
        Complex.I • fderiv ℝ (fun t => g t s) x r := by
    let J : M →L[ℝ] M :=
      (Complex.I • ContinuousLinearMap.id ℂ M).restrictScalars ℝ
    have hd : DifferentiableAt ℝ (fun t => g t s) x := fixSecond (hg s)
    have he : (fun t => g t (Complex.I • s)) = J ∘ (fun t => g t s) := by
      funext t
      exact map_smul (g t) Complex.I s
    rw [he]
    exact congrArg (fun l : U →L[ℝ] M => l r)
      (chainReal hd.hasFDerivAt J.hasFDerivAt).fderiv
  unfold altDerivative
  simp only [scalar, smul_add, smul_sub, smul_smul, Complex.I_mul_I,
    neg_smul, one_smul]
  abel

/-- Exterior differentiation commutes with the coordinate pullback.
The two terms containing the second derivative of f cancel. -/
private theorem pullExterior (a : T → T → L) (j : L →L[ℝ] M)
    (g : U → U →L[ℂ] M) (f : T → U) (x : T)
    (ha : ∀ w : T, DifferentiableAt ℝ (a w) x)
    (hg : ∀ w : U, DifferentiableAt ℝ (fun t : U × U => g t.1 t.2) (f x,w))
    (hf : ContDiffAt ℝ ∞ f x)
    (hp : ∀ᶠ t in 𝓝 x, ∀ w : T, j (a w t) = g (f t) (fderiv ℝ f t w))
    (v w : T) :
    j (fderiv ℝ (a w) x v - fderiv ℝ (a v) x w) =
      altDerivative g (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) := by
  let d := fderiv ℝ f x
  let dd := fderiv ℝ (fderiv ℝ f) x
  let φ : U × U → M := fun z => g z.1 z.2
  have h1 := hf.differentiableAt (by simp)
  have h2 : ContDiffAt ℝ 1 (fderiv ℝ f) x :=
    hf.fderiv_right (by simp [one_add_one_eq_two])
  have firstArg (r s : U) :
      fderiv ℝ φ (f x,s) (r,0) = fderiv ℝ (fun t => g t s) (f x) r := by
    have h := chainReal ((ContinuousLinearMap.id ℝ U).hasFDerivAt.prodMk
      (constReal (f x) s)) (hg s).hasFDerivAt
    exact (congrArg (fun l : U →L[ℝ] M => l r) h.fderiv).symm
  have secondArg (r s : U) :
      fderiv ℝ φ (f x,s) (0,r) = g (f x) r := by
    have h := chainReal ((constReal s (f x)).prodMk
      (ContinuousLinearMap.id ℝ U).hasFDerivAt) (hg s).hasFDerivAt
    exact congrArg (fun l : U →L[ℝ] M => l r)
      (h.unique ((g (f x)).restrictScalars ℝ).hasFDerivAt)
  have variation (r s : T) :
      j (fderiv ℝ (a s) x r) =
        fderiv ℝ (fun t => g t (d s)) (f x) (d r) + g (f x) (dd r s) := by
    let ev : (T →L[ℝ] U) →L[ℝ] U := ContinuousLinearMap.apply ℝ U s
    have hev := chainReal (h2.differentiableAt (by simp)).hasFDerivAt ev.hasFDerivAt
    have hr := chainReal (h1.hasFDerivAt.prodMk hev) (hg (d s)).hasFDerivAt
    have hl : HasFDerivAt (fun t => g (f t) (fderiv ℝ f t s))
        (j.comp (fderiv ℝ (a s) x)) x := by
      refine (chainReal (ha s).hasFDerivAt j.hasFDerivAt).congr_of_eventuallyEq ?_
      exact hp.mono fun t ht => (ht s).symm
    have e := congrArg (fun l : T →L[ℝ] M => l r) (hl.unique hr)
    change j (fderiv ℝ (a s) x r) = fderiv ℝ φ (f x,d s) (d r,dd r s) at e
    have split : (d r,dd r s) = ((d r,0) : U × U) + (0,dd r s) :=
      Prod.ext (add_zero (d r)).symm (zero_add (dd r s)).symm
    rw [e, split, map_add, firstArg, secondArg]
  have hsym : dd v w = dd w v := hf.isSymmSndFDerivAt (by simp) v w
  rw [map_sub, variation v w, variation w v, hsym]
  exact add_sub_add_right_eq_sub _ _ _

end Calculus

section Coordinates

variable (E F : Type) {P Q : Type}
  [NormedAddCommGroup E] [NormedAddCommGroup F]
  [TopologicalSpace P] [ChartedSpace E P]
  [TopologicalSpace Q] [ChartedSpace F Q]

private def chartRep (f : P → Q) (p : P) (z : E) : F :=
  (chartAt F (f p)) (f ((chartAt E p).symm z))

private theorem chartCenter (f : P → Q) (p : P) :
    chartRep E F f p ((chartAt E p) p) = (chartAt F (f p)) (f p) := by
  unfold chartRep
  rw [(chartAt E p).left_inv (mem_chart_source E p)]

private theorem inverseTendsto (p : P) :
    Tendsto (chartAt E p).symm (𝓝 ((chartAt E p) p)) (𝓝 p) := by
  have h := ((chartAt E p).symm.continuousAt
    ((chartAt E p).map_source (mem_chart_source E p))).tendsto
  rw [(chartAt E p).left_inv (mem_chart_source E p)] at h
  exact h

end Coordinates

private theorem modelRange (𝕜 E : Type) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (x : E) :
    Set.range (𝓘(𝕜,E) : E → E) ∈ 𝓝 x := by
  apply Filter.mem_of_superset Filter.univ_mem
  exact fun y _ => ⟨y,rfl⟩

section ChartCalculus

variable {E F D P Q R : Type}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup D]
  [TopologicalSpace P] [ChartedSpace E P]
  [TopologicalSpace Q] [ChartedSpace F Q]
  [TopologicalSpace R] [ChartedSpace D R]

private theorem chartTangent {𝕜 : Type} [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
    {f : P → Q} {p : P}
    (h : MDifferentiableAt 𝓘(𝕜,E) 𝓘(𝕜,F) f p) :
    HasFDerivAt (chartRep E F f p) (tangentD 𝕜 E F f p) ((chartAt E p) p) := by
  have hd := h.hasMFDerivAt.2.hasFDerivAt (modelRange 𝕜 E ((chartAt E p) p))
  exact hd

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ D]

private theorem chartSmooth {f : P → Q} {p : P}
    (h : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f p) :
    ContDiffAt ℝ ∞ (chartRep E F f p) ((chartAt E p) p) := by
  rw [contMDiffAt_iff] at h
  exact h.2.contDiffAt (modelRange ℝ E ((chartAt E p) p))

private theorem chartChain {f : P → Q} {g : Q → R} {k : P → R} {p : P}
    {l : E →L[ℝ] F} {d : F →L[ℝ] D}
    (hc : ContinuousAt f p)
    (he : ∀ᶠ z in 𝓝 p, k z = g (f z))
    (hf : HasFDerivAt (chartRep E F f p) l ((chartAt E p) p))
    (hg : HasFDerivAt (chartRep F D g (f p)) d ((chartAt F (f p)) (f p))) :
    HasFDerivAt (chartRep E D k p) (d.comp l) ((chartAt E p) p) := by
  have ht := inverseTendsto E p
  have hi : ∀ᶠ z in 𝓝 ((chartAt E p) p),
      f ((chartAt E p).symm z) ∈ (chartAt F (f p)).source :=
    (hc.tendsto.comp ht)
      ((chartAt F (f p)).open_source.mem_nhds (mem_chart_source F (f p)))
  rw [← chartCenter E F f p] at hg
  refine (chainReal hf hg).congr_of_eventuallyEq ?_
  filter_upwards [ht.eventually he, hi] with z hz hz'
  change (chartAt D (k p)) (k ((chartAt E p).symm z)) =
    (chartAt D (g (f p))) (g ((chartAt F (f p)).symm
      ((chartAt F (f p)) (f ((chartAt E p).symm z)))))
  rw [he.self_of_nhds, hz, (chartAt F (f p)).left_inv hz']

end ChartCalculus

private theorem inverseMD (𝕜 E : Type) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {P : Type} [TopologicalSpace P] [ChartedSpace E P]
    [IsManifold 𝓘(𝕜,E) ∞ P] (p : P) {z : E}
    (hz : z ∈ (chartAt E p).target) :
    MDifferentiableAt 𝓘(𝕜,E) 𝓘(𝕜,E) (chartAt E p).symm z := by
  have h : ContMDiffOn 𝓘(𝕜,E) 𝓘(𝕜,E) ∞ (chartAt E p).symm
      (chartAt E p).target := by
    apply contMDiffOn_chart_symm
  exact (h.contMDiffAt ((chartAt E p).open_target.mem_nhds hz)).mdifferentiableAt
    (by simp)

private theorem inverseReal (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {P : Type} [TopologicalSpace P] [ChartedSpace E P]
    [IsManifold 𝓘(ℝ,E) ∞ P] [IsManifold 𝓘(ℂ,E) ∞ P]
    (p : P) {z : E} (hz : z ∈ (chartAt E p).target) :
    tangentD ℝ E E (chartAt E p).symm z =
      (tangentD ℂ E E (chartAt E p).symm z).restrictScalars ℝ :=
  (chartTangent (inverseMD ℝ E p hz)).unique
    ((chartTangent (inverseMD ℂ E p hz)).restrictScalars ℝ)

section Atlas

variable {𝕜 B L T S K P : Type} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup B] [NormedSpace 𝕜 B]
  [NormedAddCommGroup L] [NormedSpace 𝕜 L]
  [NormedAddCommGroup T] [NormedSpace 𝕜 T]
  [TopologicalSpace S] [ChartedSpace B S]
  [Group K] [TopologicalSpace K] [ChartedSpace L K]
  [TopologicalSpace P] [ChartedSpace T P]

private theorem atlasProjection (π : PrincipalAtlas 𝕜 B L T S K P) :
    MDifferentiable 𝓘(𝕜,T) 𝓘(𝕜,B) π.proj := by
  have h : ContMDiff 𝓘(𝕜,T) 𝓘(𝕜,B) ∞ π.proj := by
    cases π
    assumption
  exact h.mdifferentiable (by simp)

private theorem atlasUnit (π : PrincipalAtlas 𝕜 B L T S K P) :
    ∀ p : P, π.act (p,1) = p := by
  cases π
  assumption

private theorem atlasOver (π : PrincipalAtlas 𝕜 B L T S K P) :
    ∀ (p : P) (k : K), π.proj (π.act (p,k)) = π.proj p := by
  cases π
  assumption

end Atlas

private theorem sliceMD {𝕜 D E F P K Y : Type}
    [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup D] [NormedSpace 𝕜 D]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [TopologicalSpace P] [ChartedSpace D P] [IsManifold 𝓘(𝕜,D) ∞ P]
    [TopologicalSpace K] [ChartedSpace E K] [IsManifold 𝓘(𝕜,E) ∞ K]
    [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(𝕜,F) ∞ Y]
    (r : P × K → Y)
    (hr : ContMDiff ((𝓘(𝕜,D)).prod (𝓘(𝕜,E))) 𝓘(𝕜,F) ∞ r) (p : P) :
    MDifferentiable 𝓘(𝕜,E) 𝓘(𝕜,F) (fun k => r (p,k)) := by
  have hc : ContMDiff 𝓘(𝕜,E) 𝓘(𝕜,D) ∞ (fun _ : K => p) := contMDiff_const
  have hi : ContMDiff 𝓘(𝕜,E) 𝓘(𝕜,E) ∞ (@id K) := contMDiff_id
  exact (hr.comp (hc.prodMk hi)).mdifferentiable (by simp)

/-- A local principal frame supplies lifts of every tangent vector. -/
private theorem liftsAt {B L T S K P : Type}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    [TopologicalSpace S] [ChartedSpace B S]
    [Group K] [TopologicalSpace K] [ChartedSpace L K]
    [TopologicalSpace P] [ChartedSpace T P]
    (q : PrincipalAtlas ℝ B L T S K P) (x : S) :
    ∃ p : P, q.proj p = x ∧ Function.Surjective (tangentD ℝ T B q.proj p) := by
  obtain ⟨O,s,t,hO,hx,H,_⟩ := q.frames x
  have hs : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,T) s x :=
    (H x hx).2.1.mdifferentiableAt (by simp)
  have eq : ∀ᶠ z in 𝓝 x, id z = q.proj (s z) := by
    filter_upwards [hO.mem_nhds hx] with z hz
    exact (H z hz).1.symm
  have hd := chartChain (f := s) (g := q.proj) (k := id)
    hs.continuousAt eq (chartTangent hs) (chartTangent (atlasProjection q (s x)))
  have hid : HasFDerivAt (chartRep B B (@id S) x)
      (ContinuousLinearMap.id ℝ B) ((chartAt B x) x) := by
    refine (ContinuousLinearMap.id ℝ B).hasFDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt B x).open_target.mem_nhds
      ((chartAt B x).map_source (mem_chart_source B x))] with z hz
    exact (chartAt B x).right_inv hz
  refine ⟨s x,(H x hx).1,?_⟩
  intro v
  refine ⟨tangentD ℝ B T s x v,?_⟩
  exact congrArg (fun l : B →L[ℝ] B => l v) (hd.unique hid)

section Products

variable {T V W P Y X : Type}
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace P] [ChartedSpace T P]
  [TopologicalSpace Y] [ChartedSpace V Y]
  [TopologicalSpace X] [ChartedSpace W X]

private theorem killedPair {L K : Type}
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace K] [ChartedSpace L K]
    {f : K → P} {g : K → Y} {k : K}
    (hf : MDifferentiableAt 𝓘(ℝ,L) 𝓘(ℝ,T) f k)
    (hg : MDifferentiableAt 𝓘(ℝ,L) 𝓘(ℝ,V) g k) :
    letI : ChartedSpace (T × V) (P × Y) := prodChartedSpace T P V Y
    ∀ (r : P × Y → X), MDifferentiable 𝓘(ℝ,T × V) 𝓘(ℝ,W) r →
      ∀ c : X, (∀ l : K, r (f l,g l) = c) → ∀ ξ : L,
        tangentD ℝ (T × V) W r (f k,g k)
          (tangentD ℝ L T f k ξ,tangentD ℝ L V g k ξ) = 0 := by
  letI : ChartedSpace (T × V) (P × Y) := prodChartedSpace T P V Y
  refine fun r hr c he ξ => ?_
  have dp : HasFDerivAt (chartRep L (T × V) (fun l => (f l,g l)) k)
      ((tangentD ℝ L T f k).prod (tangentD ℝ L V g k)) ((chartAt L k) k) :=
    (chartTangent hf).prodMk (chartTangent hg)
  have hd := chartChain (f := fun l => (f l,g l)) (g := r) (k := fun _ : K => c)
    (hf.continuousAt.prodMk hg.continuousAt)
    (Filter.Eventually.of_forall fun l => (he l).symm) dp
    (chartTangent (hr (f k,g k)))
  have hz : HasFDerivAt (chartRep L W (fun _ : K => c) k)
      (0 : L →L[ℝ] W) ((chartAt L k) k) :=
    constReal ((chartAt L k) k) ((chartAt W c) c)
  exact congrArg (fun l : L →L[ℝ] W => l ξ) (hd.unique hz)

/-- Differentiate the identification of the compact quotient with the
holomorphic quotient after inclusion of the reduction. -/
private theorem associatedD {U R : Type}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedSpace ℂ U] [IsScalarTower ℝ ℂ U]
    [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W]
    [TopologicalSpace R] [ChartedSpace U R]
    (i : P → R) (hi : MDifferentiable 𝓘(ℝ,T) 𝓘(ℝ,U) i)
    (r : P × Y → X) (Q : R × Y → X)
    (same : ∀ (p : P) (y : Y), r (p,y) = Q (i p,y)) :
    letI : ChartedSpace (T × V) (P × Y) := prodChartedSpace T P V Y
    letI : ChartedSpace (U × V) (R × Y) := prodChartedSpace U R V Y
    MDifferentiable 𝓘(ℝ,T × V) 𝓘(ℝ,W) r →
    MDifferentiable 𝓘(ℂ,U × V) 𝓘(ℂ,W) Q →
    ∀ (p : P) (y : Y) (v : T) (u : V),
      tangentD ℝ (T × V) W r (p,y) (v,u) =
        tangentD ℂ (U × V) W Q (i p,y) (tangentD ℝ T U i p v,u) := by
  letI : ChartedSpace (T × V) (P × Y) := prodChartedSpace T P V Y
  letI : ChartedSpace (U × V) (R × Y) := prodChartedSpace U R V Y
  refine fun hr hQ p y v u => ?_
  let f : P × Y → R × Y := fun z => (i z.1,z.2)
  let d := tangentD ℝ T U i p
  let l := ContinuousLinearMap.fst ℝ T V
  let m := ContinuousLinearMap.snd ℝ T V
  let a := ((chartAt T p) p,(chartAt V y) y)
  have df : HasFDerivAt (chartRep (T × V) (U × V) f (p,y))
      ((d.comp l).prod m) a := by
    have hl : HasFDerivAt l l a := l.hasFDerivAt
    have hd : HasFDerivAt (fun z : T × V => (chartRep T U i p z.1,z.2))
        ((d.comp l).prod m) a :=
      (chainReal hl (chartTangent (hi p))).prodMk m.hasFDerivAt
    refine hd.congr_of_eventuallyEq ?_
    have ht : ∀ᶠ z in 𝓝 a, z.2 ∈ (chartAt V y).target :=
      (continuous_snd.tendsto a) ((chartAt V y).open_target.mem_nhds
        ((chartAt V y).map_source (mem_chart_source V y)))
    filter_upwards [ht] with z hz
    change (chartRep T U i p z.1,(chartAt V y) ((chartAt V y).symm z.2)) =
      (chartRep T U i p z.1,z.2)
    rw [(chartAt V y).right_inv hz]
  have cf : ContinuousAt f (p,y) := by
    have cp : ContinuousAt (fun z : P × Y => i z.1) (p,y) :=
      (hi p).continuousAt.comp
        (show ContinuousAt (fun z : P × Y => z.1) (p,y) from continuous_fst.continuousAt)
    exact cp.prodMk continuous_snd.continuousAt
  have hc := chartChain (f := f) (g := Q) (k := r) cf
    (Filter.Eventually.of_forall fun z => same z.1 z.2) df
    ((chartTangent (hQ (i p,y))).restrictScalars ℝ)
  exact congrArg (fun l : (T × V) →L[ℝ] W => l (v,u))
    ((chartTangent (hr (p,y))).unique hc)

end Products

section Chern

variable {B L M T U S K G P R : Type}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup L] [NormedSpace ℝ L]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedSpace ℂ M]
  [IsScalarTower ℝ ℂ M]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedSpace ℂ U]
  [IsScalarTower ℝ ℂ U]
  [TopologicalSpace S] [ChartedSpace B S]
  [Group K] [TopologicalSpace K] [ChartedSpace L K]
  [Group G] [TopologicalSpace G] [ChartedSpace M G]
  [TopologicalSpace P] [ChartedSpace T P]
  [TopologicalSpace R] [ChartedSpace U R]
  [IsManifold 𝓘(ℝ,T) ∞ P]
  [IsManifold 𝓘(ℝ,U) ∞ R] [IsManifold 𝓘(ℂ,U) ∞ R]
  {π : PrincipalAtlas ℝ B L T S K P}
  {πG : PrincipalAtlas ℂ B M U S G R}

private def complexCoefficient (C : PrincipalConnection πG) (r : R) (t : U) :
    U →L[ℂ] M :=
  (C.form ((chartAt U r).symm t)).comp (tangentD ℂ U U (chartAt U r).symm t)

private theorem coefficientDiff (C : PrincipalConnection πG) (r : R) (w : U) :
    DifferentiableAt ℝ (fun z : U × U => complexCoefficient C r z.1 z.2)
      ((chartAt U r) r,w) := by
  let e := chartAt U r
  have hs : ContDiffAt ℝ ∞ (fun z : U × U =>
      C.form (e.symm z.1) (tangentD ℝ U U e.symm z.1 z.2)) (e r,w) :=
    C.smoothForm r w
  have ht : ∀ᶠ z in 𝓝 (e r,w), z.1 ∈ e.target :=
    (continuous_fst.tendsto (e r,w))
      (e.open_target.mem_nhds (e.map_source (mem_chart_source U r)))
  have he : (fun z : U × U => complexCoefficient C r z.1 z.2) =ᶠ[𝓝 (e r,w)]
      (fun z : U × U => C.form (e.symm z.1) (tangentD ℝ U U e.symm z.1 z.2)) := by
    filter_upwards [ht] with z hz
    exact congrArg (fun d : U →L[ℝ] U => C.form (e.symm z.1) (d z.2))
      (inverseReal U r hz).symm
  exact ((hs.differentiableAt (by simp)).hasFDerivAt.congr_of_eventuallyEq he).differentiableAt

/-- The complex principal splitting identifies the image of each real
horizontal lift, using the projection and connection form separately. -/
private theorem horizontalImage (C : PrincipalConnection πG) (A : PrincipalConnection π)
    (i : P → R) (hi : MDifferentiable 𝓘(ℝ,T) 𝓘(ℝ,U) i)
    (over : ∀ p : P, πG.proj (i p) = π.proj p) (j : L →L[ℝ] M)
    (compat : ∀ (p : P) (v : T),
      j (A.form p v) = C.form (i p) (tangentD ℝ T U i p v))
    (p : P) (b : B) :
    tangentD ℝ T U i p (A.horizontal p b) = C.horizontal (i p) b := by
  have d := chartChain (f := i) (g := πG.proj) (k := π.proj)
    (hi p).continuousAt (Filter.Eventually.of_forall fun a => (over a).symm)
    (chartTangent (hi p))
    ((chartTangent (atlasProjection πG (i p))).restrictScalars ℝ)
  have he := congrArg (fun l : T →L[ℝ] B => l (A.horizontal p b))
    (d.unique (chartTangent (atlasProjection π p)))
  have hb : tangentD ℂ U B πG.proj (i p)
      (tangentD ℝ T U i p (A.horizontal p b)) = b := he.trans (A.splits p b)
  have h := C.decompose (i p) (tangentD ℝ T U i p (A.horizontal p b))
  simp only [hb, ← compat, A.kills, map_zero, add_zero] at h
  exact h.symm

/-- Express the actual restriction of the connection in the two principal
charts. The derivatives of the inclusion are taken in these charts. -/
private theorem restrictionInCharts (C : PrincipalConnection πG) (A : PrincipalConnection π)
    (i : P → R) (hi : MDifferentiable 𝓘(ℝ,T) 𝓘(ℝ,U) i) (j : L →L[ℝ] M)
    (compat : ∀ (p : P) (v : T),
      j (A.form p v) = C.form (i p) (tangentD ℝ T U i p v)) (p : P) :
    ∀ᶠ z in 𝓝 ((chartAt T p) p), ∀ w : T,
      j (connectionInChart A p w z) =
        complexCoefficient C (i p) (chartRep T U i p z)
          (fderiv ℝ (chartRep T U i p) z w) := by
  let a := chartAt T p
  let b := chartAt U (i p)
  let f := chartRep T U i p
  have ht : Tendsto (fun z => i (a.symm z)) (𝓝 (a p)) (𝓝 (i p)) :=
    (hi p).continuousAt.tendsto.comp (inverseTendsto T p)
  have hb : ∀ᶠ z in 𝓝 (a p), i (a.symm z) ∈ b.source :=
    ht (b.open_source.mem_nhds (mem_chart_source U (i p)))
  filter_upwards [a.open_target.mem_nhds (a.map_source (mem_chart_source T p)),hb]
    with z hz hz'
  intro w
  have da := inverseMD ℝ T p hz
  have dc := (hi (a.symm z)).comp z da
  have bs : ContMDiffOn 𝓘(ℝ,U) 𝓘(ℝ,U) ∞ b b.source := by
    apply contMDiffOn_chart
  have db := (bs.contMDiffAt (b.open_source.mem_nhds hz')).mdifferentiableAt (by simp)
  have df : MDifferentiableAt 𝓘(ℝ,T) 𝓘(ℝ,U) f z := db.comp z dc
  have hnear : ∀ᶠ t in 𝓝 z, i (a.symm t) = b.symm (f t) := by
    have hmem : ∀ᶠ t in 𝓝 z, i (a.symm t) ∈ b.source :=
      dc.continuousAt.tendsto (b.open_source.mem_nhds hz')
    exact hmem.mono fun t h => (b.left_inv h).symm
  have dl := chartChain (f := (a.symm : T → P)) (g := i)
    (k := fun t => i (a.symm t)) da.continuousAt
    (Filter.Eventually.of_forall fun _ => rfl) (chartTangent da)
    (chartTangent (hi (a.symm z)))
  have htarget : f z ∈ b.target := b.map_source hz'
  have dr := chartChain (f := f) (g := (b.symm : U → R))
    (k := fun t => i (a.symm t)) df.continuousAt hnear (chartTangent df)
    (chartTangent (inverseMD ℝ U (i p) htarget))
  have hv : tangentD ℝ T U i (a.symm z) (tangentD ℝ T T a.symm z w) =
      tangentD ℝ U U b.symm (f z) (tangentD ℝ T U f z w) :=
    congrArg (fun l : T →L[ℝ] U => l w) (dl.unique dr)
  have htr := congrArg (fun l : U →L[ℝ] U => l (tangentD ℝ T U f z w))
    (inverseReal U (i p) htarget)
  have hdf : HasFDerivAt f (tangentD ℝ T U f z) z := chartTangent df
  have hcenter : b.symm (f z) = i (a.symm z) := b.left_inv hz'
  change j (A.form (a.symm z) (tangentD ℝ T T a.symm z w)) =
    C.form (b.symm (f z)) (tangentD ℂ U U b.symm (f z) (fderiv ℝ f z w))
  rw [compat, hcenter, hdf.fderiv]
  exact congrArg (fun u : U => C.form (i (a.symm z)) u) (hv.trans htr)

/-- The real-form condition removes the remaining holomorphic two-form
component. Here F is precisely the horizontal curvature in the descent lemma. -/
private theorem curvature11 (C : PrincipalConnection πG) (A : PrincipalConnection π)
    (i : P → R) (hi : ContMDiff 𝓘(ℝ,T) 𝓘(ℝ,U) ∞ i) (j : L →L[ℝ] M)
    (compat : ∀ (p : P) (v : T),
      j (A.form p v) = C.form (i p) (tangentD ℝ T U i p v))
    (realForm : Function.Injective (fun a : L × L => j a.1 + Complex.I • j a.2))
    (p : P)
    (hJ : ∀ b : B, tangentD ℝ T U i p (A.horizontal p (Complex.I • b)) =
      Complex.I • tangentD ℝ T U i p (A.horizontal p b))
    (b c : B) :
    horizontalCurvature A p (A.horizontal p (Complex.I • b))
      (A.horizontal p (Complex.I • c)) =
    horizontalCurvature A p (A.horizontal p b) (A.horizontal p c) := by
  let x := (chartAt T p) p
  let f := chartRep T U i p
  let g := complexCoefficient C (i p)
  let D := fun a : B => tangentD ℝ T U i p (A.horizontal p a)
  let F := fun a e : B => horizontalCurvature A p (A.horizontal p a) (A.horizontal p e)
  have him := hi.mdifferentiable (by simp)
  have hf : ContDiffAt ℝ ∞ f x := chartSmooth (hi p)
  have dx : fderiv ℝ f x = tangentD ℝ T U i p := (chartTangent (him p)).fderiv
  have ha (w : T) : DifferentiableAt ℝ (connectionInChart A p w) x := by
    have hs : ContDiffAt ℝ ∞ (fun z : T × T =>
        A.form ((chartAt T p).symm z.1)
          (tangentD ℝ T T (chartAt T p).symm z.1 z.2)) (x,w) :=
      A.smoothForm p w
    exact fixSecond (hs.differentiableAt (by simp))
  have hg (w : U) : DifferentiableAt ℝ (fun z : U × U => g z.1 z.2) (f x,w) := by
    have e : f x = (chartAt U (i p)) (i p) := chartCenter T U i p
    rw [e]
    exact coefficientDiff C (i p) w
  have he (a e : B) : j (F a e) = altDerivative g (f x) (D a) (D e) := by
    have h := pullExterior (connectionInChart A p) j g f x ha hg hf
      (restrictionInCharts C A i him j compat p) (A.horizontal p a) (A.horizontal p e)
    rw [dx] at h
    simpa only [F, D, horizontalCurvature, A.splits] using h
  have dJ (a : B) : D (Complex.I • a) = Complex.I • D a := hJ a
  let r := F (Complex.I • b) (Complex.I • c) - F b c
  let s := F (Complex.I • b) c + F b (Complex.I • c)
  have hr : j r = Complex.I • j s := by
    simp only [r, s, map_sub, map_add, he, dJ]
    exact rotateDerivative g (f x) hg (D b) (D c)
  have hp : (r,(0 : L)) = (0,s) := by
    apply realForm
    change j r + Complex.I • j 0 = j 0 + Complex.I • j s
    rw [map_zero, smul_zero, add_zero, zero_add]
    exact hr
  have hz : r = 0 := congrArg Prod.fst hp
  exact sub_eq_zero.mp hz

/-- The complex type assertion in the proof of Proposition 4.24.
R and P denote the holomorphic principal bundle and its K-reduction.
Their quotient projections are Q.proj and q.proj. The real-form hypothesis
expresses the direct sum of the compact Lie algebra and its imaginary copy.
The prescribed pullback characterizes the descended smooth closed form.
Multiplication by Complex.I on the tangent models represents J_X and J_Y. -/
theorem chern_coupling_type_one_one
    {V W Y X : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W]
    [TopologicalSpace Y] [ChartedSpace V Y]
    [TopologicalSpace X] [ChartedSpace W X]
    [IsManifold 𝓘(ℝ,B) ∞ S] [IsManifold 𝓘(ℂ,B) ∞ S]
    [IsManifold 𝓘(ℝ,V) ∞ Y] [IsManifold 𝓘(ℂ,V) ∞ Y]
    [IsManifold 𝓘(ℝ,W) ∞ X] [IsManifold 𝓘(ℂ,W) ∞ X]
    [LieGroup 𝓘(ℝ,L) ∞ K] [CompactSpace K]
    [LieGroup 𝓘(ℂ,M) ∞ G]
    (κ : K →* G) (_κinj : Function.Injective κ)
    (_κsmooth : ContMDiff 𝓘(ℝ,L) 𝓘(ℝ,M) ∞ (fun k : K => κ k))
    (realForm : Function.Bijective (fun a : L × L =>
      tangentD ℝ L M (fun k : K => κ k) 1 a.1 +
        Complex.I • tangentD ℝ L M (fun k : K => κ k) 1 a.2))
    (i : P → R) (_iinj : Function.Injective i)
    (hi : ContMDiff 𝓘(ℝ,T) 𝓘(ℝ,U) ∞ i)
    (over : ∀ p : P, πG.proj (i p) = π.proj p)
    (iequiv : ∀ (p : P) (k : K), i (π.act (p,k)) = πG.act (i p,κ k))
    (C : PrincipalConnection πG) (A : PrincipalConnection π)
    (restrictForm : ∀ (p : P) (v : T),
      tangentD ℝ L M (fun k : K => κ k) 1 (A.form p v) =
        C.form (i p) (tangentD ℝ T U i p v))
    (ρG : G → Y → Y)
    (oneG : ∀ y : Y, ρG 1 y = y)
    (mulG : ∀ (g h : G) (y : Y), ρG (g * h) y = ρG g (ρG h y))
    (holG : ContMDiff ((𝓘(ℂ,M)).prod (𝓘(ℂ,V))) 𝓘(ℂ,V) ∞
      (fun a : G × Y => ρG a.1 a.2))
    (η : Y → Form V) (hη : SmoothClosed η)
    (type11 : ∀ (y : Y) (u v : V),
      η y (Complex.I • u) (Complex.I • v) = η y u v)
    (positive : ∀ (y : Y) (u : V), u ≠ 0 → 0 < η y u (Complex.I • u))
    (μ : Y → L →L[ℝ] ℝ)
    (hμ : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,L →L[ℝ] ℝ) ∞ μ) :
    let ρ : K → Y → Y := fun k => ρG (κ k)
    letI : ChartedSpace (T × V) (P × Y) := prodChartedSpace T P V Y
    letI : ChartedSpace (U × V) (R × Y) := prodChartedSpace U R V Y
    ContMDiff ((𝓘(ℝ,V)).prod (𝓘(ℝ,L))) 𝓘(ℝ,V) ∞
      (fun z : Y × K => ρ (z.2⁻¹) z.1) →
    (∀ (k : K) (y : Y) (u v : V),
      η (ρ k y) (tangentD ℝ V V (ρ k) y u)
        (tangentD ℝ V V (ρ k) y v) = η y u v) →
    (∀ (k : K) (y : Y) (ξ : L),
      μ (ρ (k⁻¹) y) (tangentD ℝ L L (fun h : K => k⁻¹ * h * k) 1 ξ) = μ y ξ) →
    (∀ (y : Y) (ξ : L) (v : V),
      tangentD ℝ V ℝ (fun z => μ z ξ) y v =
        -(η y (tangentD ℝ L V (fun k : K => ρ (k⁻¹) y) 1 ξ) v)) →
    ∀ (q : PrincipalAtlas ℝ W L (T × V) X K (P × Y))
      (Q : PrincipalAtlas ℂ W M (U × V) X G (R × Y)),
      (∀ (a : P × Y) (k : K),
        q.act (a,k) = (π.act (a.1,k),ρ (k⁻¹) a.2)) →
      (∀ (a : R × Y) (g : G),
        Q.act (a,g) = (πG.act (a.1,g),ρG (g⁻¹) a.2)) →
      (∀ (p : P) (y : Y), q.proj (p,y) = Q.proj (i p,y)) →
      ∀ θ : X → Form W, SmoothClosed θ →
        (∀ (p : P) (y : Y) (a b : T × V),
          θ (q.proj (p,y)) (tangentD ℝ (T × V) W q.proj (p,y) a)
            (tangentD ℝ (T × V) W q.proj (p,y) b) =
              symplecticCoupling A.form μ η p y a b) →
        ∀ (x : X) (v w : W),
          θ x (Complex.I • v) (Complex.I • w) = θ x v w := by
  let ρ : K → Y → Y := fun k => ρG (κ k)
  letI : ChartedSpace (T × V) (P × Y) := prodChartedSpace T P V Y
  letI : ChartedSpace (U × V) (R × Y) := prodChartedSpace U R V Y
  refine fun actSmooth preserves equivariant moment q Q diagonal diagG same θ _ hpull x v w => ?_
  have actOne (y : Y) : ρ 1 y = y := by
    change ρG (κ 1) y = y
    rw [map_one, oneG]
  have actMul (k l : K) (y : Y) : ρ (k * l) y = ρ k (ρ l y) := by
    change ρG (κ (k * l)) y = ρG (κ k) (ρG (κ l) y)
    rw [map_mul, mulG]
  have actHol (k : K) : MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,V) (ρ k) :=
    sliceMD (𝕜 := ℂ) (D := M) (E := V) (F := V)
      (fun z : G × Y => ρG z.1 z.2) holG (κ k)
  obtain ⟨θ₀,_,_,unique,formula⟩ :=
    descended_curvature_formula (W := W) (X := X) A ρ actOne actMul actSmooth
      actHol η hη type11 positive preserves μ hμ equivariant moment q diagonal
  have hθ := unique θ hpull
  subst θ₀
  obtain ⟨⟨p,y⟩,rfl,hsurj⟩ := liftsAt q x
  let d := tangentD ℝ (T × V) W q.proj (p,y)
  let j := tangentD ℝ L M (fun k : K => κ k) 1
  have him := hi.mdifferentiable (by simp)
  have hor := horizontalImage C A i him over j restrictForm p
  have hJ (b : B) : tangentD ℝ T U i p (A.horizontal p (Complex.I • b)) =
      Complex.I • tangentD ℝ T U i p (A.horizontal p b) := by
    rw [hor, hor, map_smul]
  have hF := curvature11 C A i hi j restrictForm realForm.1 p hJ
  have dq (a : T) (u : V) : d (a,u) =
      tangentD ℂ (U × V) W Q.proj (i p,y) (tangentD ℝ T U i p a,u) :=
    associatedD (V := V) (W := W) i him q.proj Q.proj same
      (atlasProjection q) (atlasProjection Q) p y a u
  have Jq (b : B) (u : V) :
      d (A.horizontal p (Complex.I • b),Complex.I • u) =
        Complex.I • d (A.horizontal p b,u) := by
    rw [dq, dq, hJ]
    exact map_smul (tangentD ℂ (U × V) W Q.proj (i p,y)) Complex.I
      (tangentD ℝ T U i p (A.horizontal p b),u)
  -- The diagonal orbit has constant image in the associated quotient.
  let f : K → P := fun k => π.act (p,k)
  let g : K → Y := fun k => ρ (k⁻¹) y
  have hf : MDifferentiableAt 𝓘(ℝ,L) 𝓘(ℝ,T) f 1 :=
    sliceMD (𝕜 := ℝ) (D := T) (E := L) (F := T) π.act π.regularAct p 1
  have hg : MDifferentiableAt 𝓘(ℝ,L) 𝓘(ℝ,V) g 1 :=
    sliceMD (𝕜 := ℝ) (D := V) (E := L) (F := V)
      (fun z : Y × K => ρ (z.2⁻¹) z.1) actSmooth y 1
  have hf1 : f 1 = p := atlasUnit π p
  have hg1 : g 1 = y := by
    change ρ ((1 : K)⁻¹) y = y
    rw [inv_one, actOne]
  have orbit (k : K) : q.proj (f k,g k) = q.proj (p,y) := by
    have h := atlasOver Q (i p,y) (κ k)
    rw [diagG] at h
    change q.proj (π.act (p,k),ρG (κ (k⁻¹)) y) = q.proj (p,y)
    rw [same, same, iequiv, map_inv]
    exact h
  have ker (ξ : L) : d (tangentD ℝ L T f 1 ξ,tangentD ℝ L V g 1 ξ) = 0 := by
    have h := killedPair (W := W) (X := X) hf hg q.proj
      (atlasProjection q) (q.proj (p,y)) orbit ξ
    rw [hf1, hg1] at h
    exact h
  -- Remove the diagonal fundamental vector from any lift.
  have represent (a : W) : ∃ (b : B) (u : V), d (A.horizontal p b,u) = a := by
    obtain ⟨⟨t,u⟩,he⟩ := hsurj a
    let ξ := A.form p t
    let t₀ := t - tangentD ℝ L T f 1 ξ
    let u₀ := u - tangentD ℝ L V g 1 ξ
    have ht : A.form p t₀ = 0 := by
      change A.form p (t - tangentD ℝ L T (fun k : K => π.act (p,k)) 1
        (A.form p t)) = 0
      rw [map_sub, A.reproduces, sub_self]
    have hh := A.decompose p t₀
    rw [ht, map_zero, add_zero] at hh
    refine ⟨tangentD ℝ T B π.proj p t₀,u₀,?_⟩
    rw [hh]
    change d ((t,u) - (tangentD ℝ L T f 1 ξ,tangentD ℝ L V g 1 ξ)) = a
    rw [map_sub, ker, sub_zero]
    exact he
  -- On horizontal representatives, the moment correction is the curvature pairing.
  have value (b c : B) (u z : V) :
      θ (q.proj (p,y)) (d (A.horizontal p b,u)) (d (A.horizontal p c,z)) =
        η y u z - μ y (horizontalCurvature A p (A.horizontal p b) (A.horizontal p c)) := by
    simpa only [A.kills, map_zero, sub_zero] using
      formula p y (A.horizontal p b) (A.horizontal p c) u z
  obtain ⟨b,u,hv⟩ := represent v
  obtain ⟨c,z,hw⟩ := represent w
  rw [← hv, ← hw, ← Jq b u, ← Jq c z,
    value (Complex.I • b) (Complex.I • c) (Complex.I • u) (Complex.I • z),
    value b c u z, type11 y u z, hF b c]

end Chern

end NzLean.RelativelyKahlerFibrations.ChernCouplingTypeOneOne

end
