import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
Li–Sheng, arXiv:2602.13838v3, proof of Lemma 5.26, line 2205.
The analytic step upgrades locally joint convergence of holomorphic maps
in finite-dimensional charts to convergence of all real derivatives.
The one-variable locally uniform limit theorem is applied on affine
complex lines whose centers also vary.
-/

noncomputable section

open Set Filter Metric Topology
open scoped Topology ContDiff

namespace ComplexFiberBundle.Geometry.Mabuchi.HolomorphicJetLimits

set_option maxHeartbeats 2700000

universe u w

lemma filterPair {I : Type*} {X : Type*} {Z : Type*}
    {l : Filter I} {m : Filter X} {n : Filter Z}
    {a : I → X} {b : I → Z} (ha : Tendsto a l m) (hb : Tendsto b l n) :
    Tendsto (fun i => (a i,b i)) l (m ×ˢ n) := by
  intro W hW
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_prod_iff.mp hW
  have ha' : ∀ᶠ i in l, a i ∈ A := ha hA
  have hb' : ∀ᶠ i in l, b i ∈ B := hb hB
  change ∀ᶠ i in l, (a i,b i) ∈ W
  filter_upwards [ha',hb'] with i hi hj
  exact hAB (show (a i,b i) ∈ A ×ˢ B from ⟨hi,hj⟩)

lemma nhdsPair {I : Type*} {X : Type*} {Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Z]
    {l : Filter I} {a : I → X} {b : I → Z} {x : X} {z : Z}
    (ha : Tendsto a l (𝓝 x)) (hb : Tendsto b l (𝓝 z)) :
    Tendsto (fun i => (a i,b i)) l (𝓝 (x,z)) := by
  rw [nhds_prod_eq]
  exact filterPair ha hb

/-- Convergence with a moving argument at every point of the open set. -/
def Joint {I : Type*} {X : Type*} {Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Z]
    (l : Filter I) (U : Set X) (G : I → X → Z) (g : X → Z) : Prop :=
  ∀ x ∈ U, Tendsto (fun p : I × X => G p.1 p.2)
    (l ×ˢ 𝓝 x) (𝓝 (g x))

private lemma jointPoint {I : Type*} {X : Type*} {Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Z]
    {l : Filter I} {U : Set X} {G : I → X → Z} {g : X → Z}
    (h : Joint l U G g) (x : X) (hx : x ∈ U) :
    Tendsto (fun i => G i x) l (𝓝 (g x)) := by
  exact (h x hx).comp (filterPair tendsto_id tendsto_const_nhds)

private lemma jointPost {I : Type*} {X : Type*} {Z : Type*} {W : Type*}
    [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace W]
    {l : Filter I} {U : Set X} {G : I → X → Z} {g : X → Z}
    {a : Z → W} (h : Joint l U G g) (ha : Continuous a) :
    Joint l U (fun i => a ∘ G i) (a ∘ g) := by
  intro x hx
  exact (ha.tendsto (g x)).comp (h x hx)

private lemma locallyUniformOfJoint {I : Type*} {X : Type*} {Z : Type*}
    [TopologicalSpace X] [MetricSpace Z]
    {l : Filter I} [l.NeBot] {U : Set X} {G : I → X → Z} {g : X → Z}
    (h : Joint l U G g) : TendstoLocallyUniformlyOn G g l U := by
  intro W hW x hx
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_uniformity_dist.mp hW
  have hn : {p : I × X | G p.1 p.2 ∈ ball (g x) (ε / 2)} ∈
      l ×ˢ 𝓝 x := (h x hx) (ball_mem_nhds _ (half_pos hε))
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_prod_iff.mp hn
  refine ⟨B ∩ U,inter_mem (mem_nhdsWithin_of_mem_nhds hB)
    self_mem_nhdsWithin,?_⟩
  filter_upwards [hA] with i hi y hy
  have hb (j : I) (hj : j ∈ A) : dist (G j y) (g x) < ε / 2 :=
    hAB (show (j,y) ∈ A ×ˢ B from ⟨hj,hy.1⟩)
  have hlim : dist (g y) (g x) ≤ ε / 2 := by
    apply le_of_tendsto ((jointPoint h y hy.2).dist tendsto_const_nhds)
    filter_upwards [hA] with j hj
    exact (hb j hj).le
  have hlt : dist (g y) (G i y) < ε := by
    refine lt_of_le_of_lt (dist_triangle (g y) (g x) (G i y)) ?_
    rw [dist_comm (g x) (G i y)]
    linarith [hb i hi]
  have hrev : dist (G i y) (g y) < ε := by
    rw [dist_comm]
    exact hlt
  apply hsub
  first | exact hlt | exact hrev

section Samples

variable (E F : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [SMulCommClass ℝ ℂ F] [SMulCommClass ℂ ℝ F]

/-- Evaluation on a real basis is complex-linear for the complex
structure induced by the range of the differential. -/
private def samples : (E →L[ℝ] F) ≃ₗ[ℂ] (Fin (Module.finrank ℝ E) → F) := by
  classical
  let b := Module.finBasis ℝ E
  let e : (E →L[ℝ] F) →ₗ[ℂ] (Fin (Module.finrank ℝ E) → F) :=
    { toFun := fun A j => A (b j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine LinearEquiv.ofBijective e ⟨?_,?_⟩
  · intro A B h
    have hab : A.toLinearMap = B.toLinearMap := by
      apply b.ext
      intro j
      exact congrFun h j
    exact ContinuousLinearMap.ext fun v => DFunLike.congr_fun hab v
  · intro a
    refine ⟨(b.constr ℝ a).toContinuousLinearMap,?_⟩
    funext j
    change b.constr ℝ a (b j) = a j
    simp

private def rebuild [FiniteDimensional ℝ F] :
    (Fin (Module.finrank ℝ E) → F) →L[ℂ] (E →L[ℝ] F) := by
  let A := (samples E F).symm.toLinearMap
  letI : IsScalarTower ℝ ℂ (E →L[ℝ] F) :=
    ⟨fun r c d => ContinuousLinearMap.ext fun v => smul_assoc r c (d v)⟩
  exact { toLinearMap := A
          cont := (A.restrictScalars ℝ).toContinuousLinearMap.continuous }

end Samples

lemma onVector {I : Type*} {E : Type*} {F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter I} {D : I → E →L[ℝ] F} {A : E →L[ℝ] F}
    (h : Tendsto D l (𝓝 A)) (v : E) :
    Tendsto (fun i => D i v) l (𝓝 (A v)) := by
  have he : Continuous (fun L : E →L[ℝ] F => L v) := by fun_prop
  exact (he.tendsto A).comp h

/-- A joint limit gives a fixed ball on which all sufficiently late
members of the family satisfy the same norm estimate. -/
private lemma jointBallBound {I : Type*} {X : Type*} {Z : Type*}
    [MetricSpace X] [NormedAddCommGroup Z]
    {l : Filter I} {U : Set X} {x : X} {d : I × X → Z} {a : Z}
    (hx : U ∈ 𝓝 x)
    (hd : Tendsto d (l ×ˢ 𝓝 x) (𝓝 a)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ball x r ⊆ U ∧
      ∀ᶠ i in l, ∀ y ∈ ball x r, ‖d (i,y) - a‖ ≤ ε := by
  have hb : {p : I × X | dist (d p) a < ε} ∈ l ×ˢ 𝓝 x :=
    Metric.tendsto_nhds.mp hd ε hε
  obtain ⟨A,hA,V,hV,hAV⟩ := mem_prod_iff.mp hb
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem hV hx)
  refine ⟨r,hr,?_,?_⟩
  · intro y hy
    exact (hs hy).2
  filter_upwards [hA] with i hi y hy
  have he := hAV (show (i,y) ∈ A ×ˢ V from ⟨hi,(hs hy).1⟩)
  change dist (d (i,y)) a < ε at he
  rw [dist_eq_norm] at he
  exact he.le

section Analytic

variable {I : Type w} {E F : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [SMulCommClass ℝ ℂ F] [SMulCommClass ℂ ℝ F]
  [FiniteDimensional ℝ F]
  {l : Filter I} [l.NeBot] {U : Set E} {G : I → E → F} {g : E → F}

private lemma derivativeOnLine {f : E → F} {y : E}
    (hf : DifferentiableAt ℂ f y) (v : E) :
    deriv (fun z : ℂ => f (y + z • v)) 0 = fderiv ℝ f y v := by
  have hline : HasDerivAt (fun z : ℂ => y + z • v) v 0 := by
    simpa using (((hasDerivAt_id' (0 : ℂ)).smul_const v).const_add y)
  have hf' : HasFDerivAt f (fderiv ℂ f y) (y + (0 : ℂ) • v) := by
    simpa only [zero_smul,add_zero] using hf.hasFDerivAt
  have hh : HasDerivAt (fun z : ℂ => f (y + z • v))
      (fderiv ℂ f y v) 0 := hf'.comp_hasDerivAt (0 : ℂ) hline
  rw [(hf.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact hh.deriv

private lemma directionalLimit (hU : IsOpen U) (hj : Joint l U G g)
    (hd : ∀ᶠ i in l, ∀ y ∈ U, DifferentiableAt ℂ (G i) y)
    (x : E) (hx : x ∈ U) (v : E) :
    ∃ a : F, Tendsto (fun p : I × E => fderiv ℝ (G p.1) p.2 v)
      (l ×ˢ 𝓝 x) (𝓝 a) := by
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  let R : E × ℂ → E := fun p => p.1 + p.2 • v
  have hR : Continuous R := by
    unfold R
    fun_prop
  have hpre : R ⁻¹' U ∈ 𝓝 (x,(0 : ℂ)) :=
    (hR.tendsto (x,0)) (hU.mem_nhds (by simpa [R] using hx))
  rw [nhds_prod_eq] at hpre
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_prod_iff.mp hpre
  let V := interior B
  have hV : IsOpen V := isOpen_interior
  have h0 : (0 : ℂ) ∈ V := mem_interior_iff_mem_nhds.mpr hB
  have hline (y : E) (hy : y ∈ A) (z : ℂ) (hz : z ∈ V) :
      y + z • v ∈ U :=
    hAB (show (y,z) ∈ A ×ˢ B from ⟨hy,interior_subset hz⟩)
  let H : I × E → ℂ → F := fun p z => G p.1 (p.2 + z • v)
  let f : ℂ → F := fun z => g (x + z • v)
  have hgood : ∀ᶠ p in l ×ˢ 𝓝 x,
      ∀ y ∈ U, DifferentiableAt ℂ (G p.1) y :=
    (show Tendsto (fun p : I × E => p.1) (l ×ˢ 𝓝 x) l from
      tendsto_fst).eventually hd
  have hcenters : ∀ᶠ p in l ×ˢ 𝓝 x, p.2 ∈ A := tendsto_snd hA
  have hhol : ∀ᶠ p in l ×ˢ 𝓝 x, DifferentiableOn ℂ (H p) V := by
    filter_upwards [hgood,hcenters] with p hp hpA z hz
    have hw : DifferentiableAt ℂ (fun w : ℂ => p.2 + w • v) z := by
      fun_prop
    exact ((hp _ (hline _ hpA z hz)).comp z hw).differentiableWithinAt
  have hJ : Joint (l ×ˢ 𝓝 x) V H f := by
    intro z hz
    have hy : Tendsto (fun p : (I × E) × ℂ => p.1.2)
        ((l ×ˢ 𝓝 x) ×ˢ 𝓝 z) (𝓝 x) := tendsto_snd.comp tendsto_fst
    have hw : Tendsto (fun p : (I × E) × ℂ => p.2)
        ((l ×ˢ 𝓝 x) ×ˢ 𝓝 z) (𝓝 z) := tendsto_snd
    have hi : Tendsto (fun p : (I × E) × ℂ => p.1.1)
        ((l ×ˢ 𝓝 x) ×ˢ 𝓝 z) l := tendsto_fst.comp tendsto_fst
    exact (hj _ (hline x (mem_of_mem_nhds hA) z hz)).comp
      (filterPair hi ((hR.tendsto (x,z)).comp (nhdsPair hy hw)))
  have hloc := locallyUniformOfJoint hJ
  have hder : TendstoLocallyUniformlyOn (fun p => deriv (H p))
      (deriv f) (l ×ˢ 𝓝 x) V := by
    apply hloc.deriv <;> assumption
  refine ⟨deriv f 0,(hder.tendsto_at h0).congr' ?_⟩
  filter_upwards [hgood,hcenters] with p hp hpA
  have hy : p.2 ∈ U := by simpa using hline _ hpA 0 h0
  exact derivativeOnLine (hp _ hy) v

private lemma tangentError (f : E → F) (D : E →L[ℝ] F)
    {c x y : E} {r δ : ℝ}
    (hb : ∀ z ∈ ball c r, DifferentiableAt ℝ f z ∧
      ‖fderiv ℝ f z - D‖ ≤ δ)
    (hx : x ∈ ball c r) (hy : y ∈ ball c r) :
    ‖f y - f x - D (y - x)‖ ≤ δ * ‖y - x‖ := by
  let a : E → F := fun z => f z - D z
  have ha (z : E) (hz : z ∈ ball c r) :
      HasFDerivAt a (fderiv ℝ f z - D) z :=
    (hb z hz).1.hasFDerivAt.sub D.hasFDerivAt
  have hd : ∀ z ∈ ball c r, DifferentiableAt ℝ a z :=
    fun z hz => (ha z hz).differentiableAt
  have hn : ∀ z ∈ ball c r, ‖fderiv ℝ a z‖ ≤ δ := by
    intro z hz
    rw [(ha z hz).fderiv]
    exact (hb z hz).2
  have hs := (convex_ball c r).norm_image_sub_le_of_norm_fderiv_le hd hn hx hy
  have he : f y - f x - D (y - x) = a y - a x := by
    unfold a
    rw [map_sub]
    abel
  rw [he]
  simpa only [norm_sub_rev (a x) (a y),norm_sub_rev x y] using hs

/-- Identify the limit of differentials by the mean value estimate. -/
private lemma identifyDifferential (hU : IsOpen U) (hj : Joint l U G g)
    (hd : ∀ᶠ i in l, ∀ y ∈ U, DifferentiableAt ℂ (G i) y)
    (x : E) (hx : x ∈ U) (D : E →L[ℝ] F)
    (hD : Tendsto (fun p : I × E => fderiv ℝ (G p.1) p.2)
      (l ×ˢ 𝓝 x) (𝓝 D)) : HasFDerivAt g D x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r,hr,hsub,hclose⟩ :=
    jointBallBound (hU.mem_nhds hx) hD hε
  have hshift : Tendsto (fun v : E => x + v) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun v : E => x + v) by fun_prop).tendsto 0
  have hnear : ∀ᶠ v in 𝓝 (0 : E), x + v ∈ ball x r :=
    hshift (ball_mem_nhds _ hr)
  filter_upwards [hnear] with v hv
  have ht : Tendsto (fun i => ‖G i (x + v) - G i x - D v‖)
      l (𝓝 ‖g (x + v) - g x - D v‖) :=
    (((jointPoint hj _ (hsub hv)).sub (jointPoint hj x hx)).sub
      tendsto_const_nhds).norm
  refine le_of_tendsto ht ?_
  filter_upwards [hclose,hd] with i hi hdi
  have hbound : ∀ z ∈ ball x r, DifferentiableAt ℝ (G i) z ∧
      ‖fderiv ℝ (G i) z - D‖ ≤ ε := by
    intro z hz
    exact ⟨((hdi z (hsub hz)).hasFDerivAt.restrictScalars ℝ).differentiableAt,
      hi z hz⟩
  simpa only [add_sub_cancel_left] using
    tangentError (G i) D hbound (mem_ball_self hr) hv

private lemma firstLimit (hU : IsOpen U) (hj : Joint l U G g)
    (hd : ∀ᶠ i in l, ∀ y ∈ U, DifferentiableAt ℂ (G i) y)
    (x : E) (hx : x ∈ U) :
    DifferentiableAt ℂ g x ∧
    Tendsto (fun p : I × E => fderiv ℝ (G p.1) p.2)
      (l ×ˢ 𝓝 x) (𝓝 (fderiv ℝ g x)) := by
  classical
  let b := Module.finBasis ℝ E
  let T : I × E → E →L[ℝ] F := fun p => fderiv ℝ (G p.1) p.2
  have hv (j : Fin (Module.finrank ℝ E)) :=
    directionalLimit hU hj hd x hx (b j)
  choose a ha using hv
  let D := rebuild E F a
  have hs : Tendsto (fun p => samples E F (T p)) (l ×ˢ 𝓝 x) (𝓝 a) := by
    apply tendsto_pi_nhds.mpr
    intro j
    exact ha j
  have hT : Tendsto T (l ×ˢ 𝓝 x) (𝓝 D) := by
    have h := ((rebuild E F).continuous.tendsto a).comp hs
    exact h.congr' (Eventually.of_forall fun p =>
      (samples E F).symm_apply_apply (T p))
  have hreal := identifyDifferential hU hj hd x hx D hT
  have hpoint : Tendsto (fun i => fderiv ℝ (G i) x) l (𝓝 D) :=
    hT.comp (filterPair tendsto_id tendsto_const_nhds)
  have hlin (c : ℂ) (v : E) : D (c • v) = c • D v := by
    have hc : Tendsto (fun i => c • fderiv ℝ (G i) x v) l (𝓝 (c • D v)) :=
      tendsto_const_nhds.smul (onVector hpoint v)
    have he : (fun i => fderiv ℝ (G i) x (c • v)) =ᶠ[l]
        (fun i => c • fderiv ℝ (G i) x v) := by
      filter_upwards [hd] with i hi
      change fderiv ℝ (G i) x (c • v) = c • fderiv ℝ (G i) x v
      rw [((hi x hx).hasFDerivAt.restrictScalars ℝ).fderiv]
      exact (fderiv ℂ (G i) x).map_smul c v
    exact tendsto_nhds_unique ((onVector hpoint (c • v)).congr' he) hc
  let L : E →L[ℂ] F :=
    { toFun := fun v => D v
      map_add' := fun a b => map_add D a b
      map_smul' := fun c v => hlin c v
      cont := D.continuous }
  have hcomplex : HasFDerivAt g L x := by
    have hr := hreal
    rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hr ⊢
    exact hr
  refine ⟨hcomplex.differentiableAt,?_⟩
  rw [hreal.fderiv]
  exact hT

private lemma quotientLimit (hU : IsOpen U)
    (hg : ∀ y ∈ U, DifferentiableAt ℂ g y)
    (x : E) (hx : x ∈ U) (v : E) :
    Tendsto (fun p : ℝ × E => p.1⁻¹ • (g (p.2 + p.1 • v) - g p.2))
      ((𝓝[≠] (0 : ℝ)) ×ˢ 𝓝 x) (𝓝 (fderiv ℝ g x v)) := by
  let D := fderiv ℝ g x
  have hj : Joint (𝓝 x) U (fun _ : E => g) g := by
    intro y hy
    exact (hg y hy).continuousAt.tendsto.comp tendsto_snd
  have hder := (firstLimit hU hj (Eventually.of_forall fun _ => hg) x hx).2
  let m : Filter (ℝ × E) := (𝓝[≠] (0 : ℝ)) ×ˢ 𝓝 x
  have ht0 : Tendsto (fun p : ℝ × E => p.1) m (𝓝[≠] (0 : ℝ)) := tendsto_fst
  have ht : Tendsto (fun p : ℝ × E => p.1) m (𝓝 (0 : ℝ)) :=
    ht0.mono_right nhdsWithin_le_nhds
  have hy : Tendsto (fun p : ℝ × E => p.2) m (𝓝 x) := tendsto_snd
  have hn : ∀ᶠ p in m, p.1 ≠ 0 := ht0 self_mem_nhdsWithin
  have hz : Tendsto (fun p : ℝ × E => p.2 + p.1 • v) m (𝓝 x) := by
    have hv : Tendsto (fun _ : ℝ × E => v) m (𝓝 v) := tendsto_const_nhds
    simpa only [zero_smul,add_zero] using hy.add (ht.smul hv)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (‖v‖ + 1)
  have hpos : 0 < ‖v‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hδ : 0 < δ := div_pos hε hpos
  obtain ⟨r,hr,hsub,hclose⟩ :=
    jointBallBound (hU.mem_nhds hx) hder hδ
  have hcontrol := hclose.self_of_nhds
  have hbound : ∀ z ∈ ball x r, DifferentiableAt ℝ g z ∧
      ‖fderiv ℝ g z - D‖ ≤ δ := by
    intro z hzr
    exact ⟨((hg z (hsub hzr)).hasFDerivAt.restrictScalars ℝ).differentiableAt,
      hcontrol z hzr⟩
  have hnear : ∀ᶠ p in m, p.2 ∈ ball x r := hy (ball_mem_nhds _ hr)
  have hnear' : ∀ᶠ p in m, p.2 + p.1 • v ∈ ball x r := hz (ball_mem_nhds _ hr)
  filter_upwards [hn,hnear,hnear'] with p hp hpy hpz
  have he : ‖g (p.2 + p.1 • v) - g p.2 - D (p.1 • v)‖ ≤
      δ * ‖p.1 • v‖ := by
    simpa only [add_sub_cancel_left] using tangentError g D hbound hpy hpz
  have heq : p.1⁻¹ • (g (p.2 + p.1 • v) - g p.2) - D v =
      p.1⁻¹ • (g (p.2 + p.1 • v) - g p.2 - D (p.1 • v)) := by
    simp only [smul_sub,map_smul,inv_smul_smul₀ hp]
  change dist (p.1⁻¹ • (g (p.2 + p.1 • v) - g p.2)) (D v) < ε
  rw [dist_eq_norm,heq,norm_smul]
  calc
    _ ≤ ‖p.1⁻¹‖ * (δ * ‖p.1 • v‖) :=
      mul_le_mul_of_nonneg_left he (norm_nonneg _)
    _ = δ * ‖p.1⁻¹ • (p.1 • v)‖ := by
      simp only [norm_smul]
      exact mul_left_comm _ _ _
    _ = δ * ‖v‖ := by rw [inv_smul_smul₀ hp]
    _ < δ * (‖v‖ + 1) :=
      mul_lt_mul_of_pos_left (lt_add_of_pos_right _ zero_lt_one) hδ
    _ = ε := div_mul_cancel₀ ε hpos.ne'

/-- Difference quotients give holomorphic dependence of the real
Fréchet derivative, with the complex structure on its range. -/
private lemma derivativeHolomorphic (hU : IsOpen U)
    (hg : ∀ y ∈ U, DifferentiableAt ℂ g y)
    (x : E) (hx : x ∈ U) : DifferentiableAt ℂ (fderiv ℝ g) x := by
  have hv (v : E) : DifferentiableAt ℂ (fun y => fderiv ℝ g y v) x := by
    let R : ℝ × E → E := fun p => p.2 + p.1 • v
    have hR : Continuous R := by
      unfold R
      fun_prop
    have hpre : R ⁻¹' U ∈ 𝓝 ((0 : ℝ),x) :=
      (hR.tendsto (0,x)) (hU.mem_nhds (by simpa [R] using hx))
    rw [nhds_prod_eq] at hpre
    obtain ⟨A,hA,B,hB,hAB⟩ := mem_prod_iff.mp hpre
    let V := interior B ∩ U
    have hV : IsOpen V := isOpen_interior.inter hU
    have hxV : x ∈ V := ⟨mem_interior_iff_mem_nhds.mpr hB,hx⟩
    let Q : ℝ → E → F := fun t y => t⁻¹ • (g (y + t • v) - g y)
    have hQ : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ y ∈ V,
        DifferentiableAt ℂ (Q t) y := by
      have ha : A ∈ 𝓝[≠] (0 : ℝ) := mem_nhdsWithin_of_mem_nhds hA
      filter_upwards [ha] with t ht y hy
      have hy' : y + t • v ∈ U :=
        hAB (show (t,y) ∈ A ×ˢ B from ⟨ht,interior_subset hy.1⟩)
      have hs : DifferentiableAt ℂ (fun z : E => z + t • v) y := by fun_prop
      let L : F →L[ℂ] F :=
        { toFun := fun a => t⁻¹ • a
          map_add' := fun a b => smul_add _ a b
          map_smul' := fun c a => smul_comm t⁻¹ c a
          cont := continuous_const.smul continuous_id }
      exact L.differentiableAt.comp y (((hg _ hy').comp y hs).sub (hg y hy.2))
    have hj : Joint (𝓝[≠] (0 : ℝ)) V Q (fun y => fderiv ℝ g y v) := by
      intro y hy
      exact quotientLimit hU hg y hy.2 v
    exact (firstLimit hV hj hQ x hxV).1
  have hs : DifferentiableAt ℂ (fun y => samples E F (fderiv ℝ g y)) x := by
    apply differentiableAt_pi.mpr
    intro j
    exact hv (Module.finBasis ℝ E j)
  have he : fderiv ℝ g = rebuild E F ∘
      (fun y => samples E F (fderiv ℝ g y)) := by
    funext y
    exact ((samples E F).symm_apply_apply (fderiv ℝ g y)).symm
  rw [he]
  exact (rebuild E F).differentiableAt.comp x hs

private lemma allOrders (hU : IsOpen U) (hj : Joint l U G g)
    (hd : ∀ᶠ i in l, ∀ y ∈ U, DifferentiableAt ℂ (G i) y) (n : ℕ) :
    ContDiffOn ℝ n g U ∧
    Joint l U (fun i => iteratedFDeriv ℝ n (G i)) (iteratedFDeriv ℝ n g) := by
  induction n generalizing F with
  | zero =>
      constructor
      · simp only [Nat.cast_zero,contDiffOn_zero]
        intro x hx
        exact (firstLimit hU hj hd x hx).1.continuousAt.continuousWithinAt
      · simp only [iteratedFDeriv_zero_eq_comp]
        refine jointPost hj ?_
        fun_prop
  | succ n ih =>
      letI : IsScalarTower ℝ ℂ (E →L[ℝ] F) :=
        ⟨fun r c d => ContinuousLinearMap.ext fun v => smul_assoc r c (d v)⟩
      letI : SMulCommClass ℝ ℂ (E →L[ℝ] F) :=
        ⟨fun r c d => ContinuousLinearMap.ext fun v => smul_comm r c (d v)⟩
      letI : SMulCommClass ℂ ℝ (E →L[ℝ] F) :=
        ⟨fun c r d => ContinuousLinearMap.ext fun v => smul_comm c r (d v)⟩
      have hj' : Joint l U (fun i => fderiv ℝ (G i)) (fderiv ℝ g) := by
        intro x hx
        exact (firstLimit hU hj hd x hx).2
      have hd' : ∀ᶠ i in l, ∀ y ∈ U,
          DifferentiableAt ℂ (fderiv ℝ (G i)) y := by
        filter_upwards [hd] with i hi y hy
        exact derivativeHolomorphic hU hi y hy
      have step := ih (F := E →L[ℝ] F) hj' hd'
      have hdiff : DifferentiableOn ℝ g U := by
        intro x hx
        exact ((firstLimit hU hj hd x hx).1.hasFDerivAt.restrictScalars ℝ).differentiableAt.differentiableWithinAt
      constructor
      · rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen hU]
        simp [hdiff,step.1]
      · intro x hx
        simp only [Nat.succ_eq_add_one,iteratedFDeriv_succ_eq_comp_right]
        exact (jointPost step.2
          (continuousMultilinearCurryRightEquiv' ℝ n E F).symm.continuous) x hx

end Analytic

private lemma realTower (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
    IsScalarTower ℝ ℂ E := by
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  refine ⟨?_⟩
  intro r c v
  rw [Algebra.smul_def r c]
  exact mul_smul (algebraMap ℝ ℂ r) c v

lemma realFinite (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] :
    letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
    FiniteDimensional ℝ E := by
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  letI : IsScalarTower ℝ ℂ E := realTower E
  exact FiniteDimensional.trans ℝ ℂ E

/-- Smoothness of the limit and joint convergence of the actual real
Fréchet derivatives used in the smooth compact-open topology. -/
theorem realJetLimit {I : Type w} {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {l : Filter I} [l.NeBot] {U : Set E} {G : I → E → E} {g : E → E}
    (hU : IsOpen U) (hj : Joint l U G g)
    (hd : ∀ᶠ i in l, ∀ y ∈ U, DifferentiableAt ℂ (G i) y)
    (x : E) (hx : x ∈ U) :
    letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
    ContDiffAt ℝ ∞ g x ∧
    Tendsto (fun p : I × E => fderiv ℝ (G p.1) p.2)
      (l ×ˢ 𝓝 x) (𝓝 (fderiv ℝ g x)) ∧
    ∀ n : ℕ, Tendsto (fun p : I × E => iteratedFDeriv ℝ n (G p.1) p.2)
      (l ×ˢ 𝓝 x) (𝓝 (iteratedFDeriv ℝ n g x)) := by
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  letI : IsScalarTower ℝ ℂ E := realTower E
  letI : FiniteDimensional ℝ E := realFinite E
  letI : SMulCommClass ℝ ℂ E :=
    ⟨fun r c v => smul_comm (algebraMap ℝ ℂ r) c v⟩
  letI : SMulCommClass ℂ ℝ E :=
    ⟨fun c r v => smul_comm c (algebraMap ℝ ℂ r) v⟩
  have hc : ContDiffOn ℝ ∞ g U := by
    apply contDiffOn_infty.mpr
    intro n
    exact (allOrders hU hj hd n).1
  exact ⟨hc.contDiffAt (hU.mem_nhds hx),
    (firstLimit hU hj hd x hx).2,
    fun n => (allOrders hU hj hd n).2 x hx⟩

end ComplexFiberBundle.Geometry.Mabuchi.HolomorphicJetLimits

end