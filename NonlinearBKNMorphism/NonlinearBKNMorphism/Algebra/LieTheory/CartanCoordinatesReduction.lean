import NonlinearBKNMorphism.Algebra.LieTheory.CartanProductProperness
import NonlinearBKNMorphism.Algebra.LieTheory.SmoothCartanCosetInjection
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section

open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NzLean.NonlinearHarmonicMetrics.CartanProductDifferentialRank

namespace ComplexFiberBundle.Algebra.LieGroups

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ConnectedSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℂ,E) ∞ G]


set_option maxSynthPendingDepth 6
open CartanProperness CosetDescent
variable [IsTopologicalGroup G]
/-- Compatibility with the normalized chart used in the Cartan product
rank calculation. No existence of an exponential chart is assumed. -/
private theorem regularChart (hG : IsComplexReductive E G) :
    ∃ c : ExpChart G E,
      (∀ X g, ExpGraph E G X g ↔ c.exp X = g) ∧
      (∀ X, chartD E E c.exp 0 X = X) ∧
      MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) c.exp ∧
      (∀ᶠ y in 𝓝 (1 : G), MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) c.exp.symm y) := by
  letI : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  obtain ⟨q,hs,hz,dq,di,add,d,graph⟩ := canonicalCartanExponential hG
  have ar (X : E) (s t : ℝ) : q ((s+t) • X) = q (s • X) * q (t • X) := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) (s+t), RCLike.real_smul_eq_coe_smul (K := ℂ) s,
       RCLike.real_smul_eq_coe_smul (K := ℂ) t, RCLike.ofReal_add]
    exact add X (s : ℂ) (t : ℂ)
  have prod (g : G) : ∀ᶠ p in 𝓝 (0 : E × E),
      DifferentiableAt ℂ (chartProduct q g) p := by
    let k := fun p : E × E => g * q p.1 * g⁻¹ * q p.2
    have mk {a b : E × E → G} {p : E × E}
        (da : MDifferentiableAt 𝓘(ℂ,E × E) 𝓘(ℂ,E) a p)
        (db : MDifferentiableAt 𝓘(ℂ,E × E) 𝓘(ℂ,E) b p) :
        MDifferentiableAt 𝓘(ℂ,E × E) 𝓘(ℂ,E) (fun x => a x * b x) p :=
      (hG.1 (a p,b p)).comp p (da.prodMk db)
    have dk : MDifferentiable 𝓘(ℂ,E × E) 𝓘(ℂ,E) k := by
      intro p
      have df : MDifferentiableAt 𝓘(ℂ,E × E) 𝓘(ℂ,E) (fun x : E × E => x.1) p :=
        mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_fst
      have ds : MDifferentiableAt 𝓘(ℂ,E × E) 𝓘(ℂ,E) (fun x : E × E => x.2) p :=
        mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_snd
      exact mk (mk (mk mdifferentiableAt_const ((dq p.1).comp p df))
        mdifferentiableAt_const) ((dq p.2).comp p ds)
    have tk : Tendsto k (𝓝 0) (𝓝 1) := by
      have e : k 0 = 1 := by simp [k,hz]
      simpa only [e] using (dk 0).continuousAt.tendsto
    filter_upwards [tk.eventually di] with p hp
    exact mdifferentiableAt_iff_differentiableAt.mp (hp.comp p (dk p))
  have reg (g : G) : ∀ᶠ p in 𝓝 (0 : E × E),
      DifferentiableAt ℂ (chartProduct q g) p ∧
      DifferentiableAt ℂ (fderiv ℂ (chartProduct q g)) p := by
    filter_upwards [(prod g).eventually_nhds] with p hp
    exact ⟨hp.self_of_nhds,differentiableAt_jacobian hp⟩
  exact ⟨⟨q,hs,hz,ar,reg⟩,graph,d,dq,di⟩


/-- Tangent spanning, in terms of the real-time one-parameter subgroups. -/
def CompactSpans (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] (L : Subgroup G) : Prop :=
  ∀ Z : E, ∃ Y ∈ subgroupLie E G L, ∃ A ∈ subgroupLie E G L, Complex.I • Y + A = Z

variable (hG : IsComplexReductive E G) (L : Subgroup G) (hL : IsMaximalCompact L)
    (c : ExpChart G E)
    (graph : ∀ X g, ExpGraph E G X g ↔ c.exp X = g)
    (hol : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) c.exp)
    (di : ∀ᶠ y in 𝓝 (1 : G), MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) c.exp.symm y)
    (span : CompactSpans E L)

include hG graph span in
private theorem fullRank (X : compactLie c L hL.1) (a : L) :
    Function.Bijective (differential c L hL.1 X a) := by
  have hm : ∀ K : Subgroup G, L ≤ K → IsCompact (K : Set G) → K = L :=
    fun K h₁ h₂ => le_antisymm (hL.2 K h₂ h₁) h₁
  obtain ⟨r,v⟩ := transportedRange c L hL.1 hm
  refine ⟨cartanProductImmersion hG c graph L hL X a,?_⟩
  intro Z
  obtain ⟨Y,hY,B,hB,eq⟩ := span Z
  rw [← cartanCompactLieCoe hG c graph L hL.1] at hY hB
  have h : Z ∈ LinearMap.range (differential c L hL.1 0 1) :=
    ⟨(⟨Y,hY⟩,⟨B,hB⟩),(v _ _).trans eq⟩
  rw [(r 0 1).2.1,← (r X a).2.1] at h
  exact h

include hol in
private theorem smoothExp :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.exp := by
  intro x
  exact NonlinearHodge.PaperGeometry.Submersion.smoothAt_of_holomorphicCoordinate
    isOpen_univ (fun y _ => hol y) x (mem_univ x)

include di in
private theorem smoothLog :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.exp.symm (1 : G) := by
  letI : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let a := chartAt E (1 : G)
  have ha : 1 ∈ a.source := mem_chart_source E _
  have ht : Tendsto a.symm (𝓝 (a 1)) (𝓝 1) := by
    simpa only [a.left_inv ha] using (a.symm.continuousAt (a.map_source ha)).tendsto
  have d : ∀ᶠ y in 𝓝 (a 1), DifferentiableAt ℂ (c.exp.symm ∘ a.symm) y := by
    filter_upwards [a.open_target.mem_nhds (a.map_source ha),ht.eventually di] with z hz hz'
    have da := (mdifferentiable_chart (I := 𝓘(ℂ,E)) (1 : G)).mdifferentiableAt_symm hz
    exact mdifferentiableAt_iff_differentiableAt.mp (hz'.comp z da)
  have r := contDiffAt_of_eventually_differentiableAt d
  apply contMDiffAt_iff.mpr
  exact ⟨di.self_of_nhds.continuousAt, by simpa [a,mfld_simps] using r.contDiffWithinAt (s := range 𝓘(ℝ,E))⟩

private theorem smoothLocalSurjection {D F : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (f : D → F) (hf : ContDiffAt ℝ ∞ f 0) (hz : f 0 = 0)
    (h : Function.Bijective (fderiv ℝ f 0)) :
    ∃ u : F → D, u 0 = 0 ∧ ContDiffAt ℝ ∞ u 0 ∧ ∀ᶠ y in 𝓝 0, f (u y) = y := by
  letI : CompleteSpace D := FiniteDimensional.completeSpace ℝ D
  let A : D ≃L[ℝ] F :=
    (LinearEquiv.ofBijective (fderiv ℝ f 0).toLinearMap h).toContinuousLinearEquiv
  have d : HasFDerivAt f (A : D →L[ℝ] F) 0 :=
    (hf.differentiableAt (by simp)).hasFDerivAt
  let b := ContDiffAt.toOpenPartialHomeomorph f hf d (by simp)
  have h0 : 0 ∈ b.source := hf.mem_toOpenPartialHomeomorph_source d (by simp)
  have hi : ContDiffAt ℝ ∞ b.symm (f 0) := hf.to_localInverse d (by simp)
  have ht : f 0 ∈ b.target := b.map_source h0
  rw [hz] at hi ht
  have e : b.symm (f 0) = 0 := b.left_inv h0
  rw [hz] at e
  refine ⟨b.symm,e,hi,?_⟩
  filter_upwards [b.open_target.mem_nhds ht] with y hy
  exact b.right_inv hy

include hG graph hol di span in
private theorem localProduct (X : compactLie c L hL.1) (a : L) :
    ∃ u : G → compactLie c L hL.1, ∃ v : G → G,
      ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,compactLie c L hL.1) ∞ u (cartan c L hL.1 (X,a)) ∧
      ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ v (cartan c L hL.1 (X,a)) ∧
      ∀ᶠ z in 𝓝 (cartan c L hL.1 (X,a)), v z ∈ L ∧
        c.exp (Complex.I • (u z : E)) * v z = z := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  letI : LieGroup 𝓘(ℝ,E) ∞ G := cartanRealLieGroup hG
  let D := compactLie c L hL.1
  let pt := cartan c L hL.1 (X,a)
  let q := c.exp (Complex.I • (X : E))
  let T := fun g : G => q⁻¹ * (g * (a : G)⁻¹)
  let m := fun p : D × D => cartan c L hL.1 (X+p.1, expIn c L hL.1 p.2 * a)
  let f := transported c L hL.1 X a
  have neg (v : E) : c.exp (-v) = (c.exp v)⁻¹ := by
    have e : c.exp v * c.exp (-v) = 1 := by
      simpa only [add_neg_cancel,zero_smul,neg_smul,one_smul,c.exp_zero]
        using (c.exp_add v 1 (-1)).symm
    exact eq_inv_of_mul_eq_one_right e
  have defn (p : D × D) : f p = c.exp.symm (T (m p)) := by
    unfold f transported
    rw [neg]
  have hp : T pt = 1 := by
    change q⁻¹ * (q * (a : G) * (a : G)⁻¹) = 1
    rw [mul_inv_cancel_right,inv_mul_cancel]
  have ht : (1 : G) ∈ c.exp.target := by
    simpa only [c.exp_zero] using c.exp.map_source c.zero_mem
  have hz : c.exp.symm (1 : G) = 0 := by
    simpa only [c.exp_zero] using c.exp.left_inv c.zero_mem
  have hm : m 0 = pt := by
    change c.exp (Complex.I • ((X+(0 : D) : D) : E)) *
      (c.exp (0 : E) * (a : G)) = q * (a : G)
    rw [add_zero,c.exp_zero,one_mul]
  have dt : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ T :=
    contMDiff_const.mul (contMDiff_id.mul contMDiff_const)
  have de := smoothExp c hol
  have dl := smoothLog c di
  let F : D →L[ℝ] E := Complex.I • D.subtypeL
  have dm : ContMDiff 𝓘(ℝ,D × D) 𝓘(ℝ,E) ∞ m := by
    have u : ContMDiff 𝓘(ℝ,D × D) 𝓘(ℝ,E) ∞ (fun p : D × D => F (X+p.1)) :=
      contMDiff_iff_contDiff.mpr (F.contDiff.comp (contDiff_const.add contDiff_fst))
    have v : ContMDiff 𝓘(ℝ,D × D) 𝓘(ℝ,E) ∞ (fun p : D × D => (p.2 : E)) :=
      contMDiff_iff_contDiff.mpr (D.subtypeL.contDiff.comp contDiff_snd)
    exact (de.comp u).mul ((de.comp v).mul contMDiff_const)
  have tm : T (m 0) = 1 := by rw [hm,hp]
  have df : ContDiffAt ℝ ∞ f 0 := by
    rw [funext defn]
    have dr : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.exp.symm (T (m 0)) := tm.symm ▸ dl
    exact contMDiffAt_iff_contDiffAt.mp (dr.comp (f := T ∘ m) 0 ((dt.comp dm) 0))
  have fz : f 0 = 0 := by rw [defn,tm,hz]
  obtain ⟨b,bz,db,eb⟩ := smoothLocalSurjection f df fz
    (fullRank hG L hL c graph span X a)
  let t := c.exp.symm ∘ T
  have t0 : t pt = 0 := by rw [show t pt = c.exp.symm (T pt) from rfl,hp,hz]
  have dt' : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ t pt := by
    have dr : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.exp.symm (T pt) := hp.symm ▸ dl
    exact dr.comp pt (dt pt)
  let w := b ∘ t
  have dw : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,D × D) ∞ w pt := by
    rw [← t0] at db
    exact (contMDiffAt_iff_contDiffAt.mpr db).comp pt dt'
  have u : ContMDiff 𝓘(ℝ,D × D) 𝓘(ℝ,D) ∞ (fun p : D × D => X+p.1) :=
    contMDiff_iff_contDiff.mpr (contDiff_const.add contDiff_fst)
  have v : ContMDiff 𝓘(ℝ,D × D) 𝓘(ℝ,E) ∞ (fun p : D × D => (p.2 : E)) :=
    contMDiff_iff_contDiff.mpr (D.subtypeL.contDiff.comp contDiff_snd)
  refine ⟨fun z => X+(w z).1,fun z => c.exp ((w z).2 : E) * (a : G),
    (u _).comp pt dw,(((de.comp v).mul contMDiff_const) _).comp pt dw,?_⟩
  have re : Tendsto t (𝓝 pt) (𝓝 0) := t0 ▸ dt'.continuousAt.tendsto
  have near : Tendsto T (𝓝 pt) (𝓝 1) := hp ▸ (dt.continuous.tendsto pt)
  have n : Tendsto ((T ∘ m) ∘ w) (𝓝 pt) (𝓝 1) := by
    have e : w pt = b 0 := congrArg b t0

    simpa only [Function.comp_apply,e,bz,tm] using
      ((dt.comp dm) _).continuousAt.tendsto.comp dw.continuousAt.tendsto
  filter_upwards [re.eventually eb,near.eventually (c.exp.open_target.mem_nhds ht),
    n.eventually (c.exp.open_target.mem_nhds ht)] with y hy hy' hy''
  refine ⟨L.mul_mem (expIn c L hL.1 (w y).2).property a.property,?_⟩
  have eq : c.exp.symm (T (m (w y))) = c.exp.symm (T y) := (defn _).symm.trans hy
  have qeq := c.exp.symm.injOn hy'' hy' eq
  exact mul_right_cancel (mul_left_cancel qeq)

include hG graph hol di span in
private theorem globalProduct (y : G) :
    ∃ u : G → compactLie c L hL.1, ∃ v : G → L,
      ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,compactLie c L hL.1) ∞ u y ∧
      ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun z => (v z : G)) y ∧
      ∀ᶠ z in 𝓝 y, c.exp (Complex.I • (u z : E)) * (v z : G) = z := by
  classical
  let D := compactLie c L hL.1
  have hD : (D : Set E) = subgroupLie E G L := cartanCompactLieCoe hG c graph L hL.1
  let R := Set.range (cartan c L hL.1)
  have eq : R = Set.range (cartanProductMap (E := E) L) := by
    ext z
    constructor
    · rintro ⟨⟨X,a⟩,rfl⟩
      let Y : ↥(subgroupLie E G L) := ⟨X.val,by rw [← hD]; exact X.property⟩
      refine ⟨(Y,a),?_⟩
      exact congrArg (fun b : G => b * (a : G))
        ((graph _ _).mp (cartanImaginaryExpGraph L Y)).symm
    · rintro ⟨⟨Y,a⟩,rfl⟩
      let X : D := ⟨Y.val,by change Y.val ∈ (D : Set E); rw [hD]; exact Y.property⟩
      refine ⟨(X,a),?_⟩
      exact congrArg (fun b : G => b * (a : G))
        ((graph _ _).mp (cartanImaginaryExpGraph L Y))
  have closed : IsClosed R := by
    rw [eq]
    exact (properCartanProduct hG L hL).isClosed_range
  have op : IsOpen R := by
    apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨⟨X,a⟩,rfl⟩
    obtain ⟨u,v,_,_,hv⟩ := localProduct hG L hL c graph hol di span X a
    filter_upwards [hv] with b hb
    exact ⟨(u b,⟨v b,hb.1⟩),hb.2⟩
  have allR := IsClopen.eq_univ (show IsClopen R from ⟨closed,op⟩)
    (Set.range_nonempty _)
  have hy : y ∈ R := by rw [allR]; exact Set.mem_univ _
  obtain ⟨⟨X,a⟩,rfl⟩ := hy
  obtain ⟨u,v,hu,dv,hv⟩ := localProduct hG L hL c graph hol di span X a
  let V : G → L := fun z => if hz : v z ∈ L then ⟨v z,hz⟩ else 1
  have e : (fun z => (V z : G)) =ᶠ[𝓝 (cartan c L hL.1 (X,a))] v := by
    filter_upwards [hv] with z hz
    simp [V,hz.1]
  refine ⟨u,V,hu,dv.congr_of_eventuallyEq e,?_⟩
  filter_upwards [hv,e] with z hz he
  change (V z : G) = v z at he
  rw [he]
  exact hz.2

section SubgroupCharts
variable {H F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [ChartedSpace F H] [IsManifold 𝓘(ℝ,F) ∞ H] [LieGroup 𝓘(ℝ,F) ∞ H]
  {K : Subgroup H} {W V : Submodule ℝ F} (B : CosetBox K W V)

/-- A smooth map into the surrounding group with image in K is smooth
for the induced subgroup atlas. -/
private theorem subgroupMapAt {f : H → K} {x : H}
    (hf : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ (fun y => (f y : H)) x) :
    letI := B.subgroupCharts
    ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,V) ∞ f x := by
  letI := B.subgroupCharts
  letI : IsManifold 𝓘(ℝ,V) ∞ K := B.subgroup_manifold
  let k := f x
  let e := chartAt V k
  let a := B.chart (B.w₀,B.v₀) * (k : H)⁻¹
  have hk : k ∈ e.source := mem_chart_source V k
  have hp : a * (k : H) ∈ B.patch := hk
  have ds : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ (fun y => a * (f y : H)) x :=
    contMDiffAt_const.mul hf
  have dv : ContMDiff 𝓘(ℝ,W × V) 𝓘(ℝ,V) ∞ (fun p : W × V => p.2) :=
    contMDiff_iff_contDiff.mpr contDiff_snd
  have hu : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,V) ∞ (fun y => e (f y)) x :=
    (dv _).comp x ((B.smooth_symm_patch hp).comp x ds)
  have hs : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ e.symm e.target := contMDiffOn_chart_symm
  have hd := (hs.contMDiffAt (e.open_target.mem_nhds (e.map_source hk))).comp x hu
  apply hd.congr_of_eventuallyEq
  filter_upwards [ds.continuousAt.eventually (B.open_patch.mem_nhds hp)] with y hy
  exact (e.left_inv hy).symm
end SubgroupCharts

/-- Both coset projections have smooth local sections, to specify
precisely the standard smooth quotient structures. -/
def HasCartanCosetDiffeomorphism (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace E G] (L : Subgroup G) (K : Subgroup L) : Prop :=
    ∃ (D : Submodule ℝ E) (V : Submodule ℝ E) (W : Submodule ℝ V) (U : Submodule ℝ E)
      (a : ChartedSpace V L) (b : ChartedSpace W (L ⧸ K))
      (c : ChartedSpace U (G ⧸ K.map L.subtype)),
      letI := a
      letI := b
      letI := c
      (D : Set E) = subgroupLie E G L ∧
      IsManifold 𝓘(ℝ,V) ∞ L ∧ LieGroup 𝓘(ℝ,V) ∞ L ∧
      ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ (Subtype.val : L → G) ∧
      IsManifold 𝓘(ℝ,W) ∞ (L ⧸ K) ∧ IsManifold 𝓘(ℝ,U) ∞ (G ⧸ K.map L.subtype) ∧
      ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,W) ∞ (QuotientGroup.mk : L → L ⧸ K) ∧
      ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,U) ∞ (QuotientGroup.mk : G → G ⧸ K.map L.subtype) ∧
      (∀ q : L ⧸ K, ∃ s : L ⧸ K → L,
        ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,V) ∞ s q ∧
        ∀ᶠ y in 𝓝 q, (QuotientGroup.mk (s y) : L ⧸ K) = y) ∧
      (∀ q : G ⧸ K.map L.subtype, ∃ s : G ⧸ K.map L.subtype → G,
        ContMDiffAt 𝓘(ℝ,U) 𝓘(ℝ,E) ∞ s q ∧
        ∀ᶠ y in 𝓝 q, (QuotientGroup.mk (s y) : G ⧸ K.map L.subtype) = y) ∧
      ∃ g : D × (L ⧸ K) → G ⧸ K.map L.subtype,
        ContMDiff ((𝓘(ℝ,D)).prod 𝓘(ℝ,W)) 𝓘(ℝ,U) ∞ g ∧
        (∀ (X : D) (a : L) (x : G), ExpGraph E G (Complex.I • (X : E)) x →
          g (X, QuotientGroup.mk a) = QuotientGroup.mk (x * (a : G))) ∧
        ∃ j : G ⧸ K.map L.subtype → D × (L ⧸ K),
          ContMDiff 𝓘(ℝ,U) ((𝓘(ℝ,D)).prod 𝓘(ℝ,W)) ∞ j ∧
          Function.LeftInverse j g ∧ Function.RightInverse j g

include hG hL span in
private theorem cartanSmoothPair (K : Subgroup L) (hK : IsClosed (K : Set L)) :
    HasCartanCosetDiffeomorphism E L K := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  letI : LieGroup 𝓘(ℝ,E) ∞ G := cartanRealLieGroup hG
  obtain ⟨e,graph,_,hol,di⟩ := regularChart hG
  let D := compactLie e L hL.1
  have hD : (D : Set E) = subgroupLie E G L := cartanCompactLieCoe hG e graph L hL.1
  letI : CompactSpace L := isCompact_iff_compactSpace.mp hL.1
  letI : SecondCountableTopology L :=
    (show Topology.IsInducing (Subtype.val : L → G) from ⟨rfl⟩).secondCountableTopology
  have hk : IsCompact (K : Set L) := hK.isCompact
  have hkg : IsCompact ((K.map L.subtype : Subgroup G) : Set G) :=
    hk.image (continuous_subtype_val : Continuous (Subtype.val : L → G))
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hk
  letI : CompactSpace (K.map L.subtype) := isCompact_iff_compactSpace.mp hkg
  obtain ⟨U,T,⟨Q⟩⟩ := exists_cosetBox (E := E) (K.map L.subtype)
  let c := Q.quotientCharts
  letI := c
  letI : IsManifold 𝓘(ℝ,U) ∞ (G ⧸ K.map L.subtype) := Q.quotient_manifold
  have hπ := Q.smooth_projection
  obtain ⟨R,V,⟨A⟩⟩ := exists_cosetBox (E := E) L
  let a := A.subgroupCharts
  letI := a
  letI : IsManifold 𝓘(ℝ,V) ∞ L := A.subgroup_manifold
  letI : LieGroup 𝓘(ℝ,V) ∞ L := A.subgroup_lieGroup
  have hinc := A.smooth_subtype
  obtain ⟨W,Y,⟨B⟩⟩ := exists_cosetBox (E := V) K
  let b := B.quotientCharts
  letI := b
  letI : IsManifold 𝓘(ℝ,W) ∞ (L ⧸ K) := B.quotient_manifold
  let f : D × L → G ⧸ K.map L.subtype := fun p =>
    QuotientGroup.mk (e.exp (Complex.I • (p.1 : E)) * (p.2 : G))
  have hf : ContMDiff ((𝓘(ℝ,D)).prod 𝓘(ℝ,V)) 𝓘(ℝ,U) ∞ f := by
    let C : D →L[ℝ] E := Complex.I • D.subtypeL
    have hC : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ C := contMDiff_iff_contDiff.mpr C.contDiff
    have he : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.exp := smoothExp e hol
    have h₁ : ContMDiff ((𝓘(ℝ,D)).prod 𝓘(ℝ,V)) 𝓘(ℝ,E) ∞
        (fun p : D × L => e.exp (C p.1)) := (he.comp hC).comp contMDiff_fst
    have h₂ : ContMDiff ((𝓘(ℝ,D)).prod 𝓘(ℝ,V)) 𝓘(ℝ,E) ∞
        (fun p : D × L => (p.2 : G)) := hinc.comp contMDiff_snd
    exact hπ.comp (h₁.mul h₂)
  have inv (X : D) (a : L) (k : K) : f (X,a * k.val) = f (X,a) := by
    symm
    apply QuotientGroup.eq.mpr
    change (e.exp (Complex.I • (X : E)) * (a : G))⁻¹ *
      (e.exp (Complex.I • (X : E)) * ((a : G) * (k.val : G))) ∈ K.map L.subtype
    rw [← mul_assoc _ (a : G) (k.val : G),inv_mul_cancel_left]
    exact ⟨k.val,k.property,rfl⟩
  let g := fun z : D × (L ⧸ K) =>
    factor K (fun h => f (z.1,h)) (fun h k => inv z.1 h k) z.2
  have ag (X : D) (r : L) : g (X,QuotientGroup.mk r) = f (X,r) := rfl
  have dg : ContMDiff ((𝓘(ℝ,D)).prod 𝓘(ℝ,W)) 𝓘(ℝ,U) ∞ g := by
    intro z
    obtain ⟨s,hs,hsec⟩ := B.local_section z.2
    have h₁ : ContMDiffAt ((𝓘(ℝ,D)).prod 𝓘(ℝ,W)) 𝓘(ℝ,D) ∞
        (fun y : D × (L ⧸ K) => y.1) z := contMDiff_fst z
    have h₂ : ContMDiffAt ((𝓘(ℝ,D)).prod 𝓘(ℝ,W)) 𝓘(ℝ,W) ∞
        (fun y : D × (L ⧸ K) => y.2) z := contMDiff_snd z
    have hlocal : ContMDiffAt ((𝓘(ℝ,D)).prod 𝓘(ℝ,W)) 𝓘(ℝ,U) ∞
        (fun y => f (y.1,s y.2)) z :=
      (hf (z.1,s z.2)).comp (f := fun y : D × (L ⧸ K) => (y.1,s y.2)) z (h₁.prodMk (hs.comp z h₂))
    apply hlocal.congr_of_eventuallyEq
    filter_upwards [(continuous_snd.tendsto z).eventually hsec] with y hy
    exact (congrArg (fun q => g (y.1,q)) hy).symm.trans (ag y.1 (s y.2))
  have inject : Function.Injective g := by
    rintro ⟨X,u⟩ ⟨Y,v⟩ eq
    obtain ⟨a,rfl⟩ : ∃ a : L, QuotientGroup.mk a = u := Quotient.exists_rep u
    obtain ⟨b,rfl⟩ : ∃ b : L, QuotientGroup.mk b = v := Quotient.exists_rep v
    have hx : (X : E) ∈ subgroupLie E G L := by rw [← hD]; exact X.property
    have hy : (Y : E) ∈ subgroupLie E G L := by rw [← hD]; exact Y.property
    let X' : ↥(subgroupLie E G L) := ⟨X.val,hx⟩
    let Y' : ↥(subgroupLie E G L) := ⟨Y.val,hy⟩
    obtain ⟨at_mk,inj,_⟩ := cartanCosetMapProperties hG L hL K
    have eq' : cartanCosetMap L K (X', QuotientGroup.mk a) =
        cartanCosetMap L K (Y', QuotientGroup.mk b) := by
      rw [at_mk X' a _ ((graph _ _).mpr rfl), at_mk Y' b _ ((graph _ _).mpr rfl)]
      rw [ag,ag] at eq
      exact eq
    have iv := inj eq'
    have ee : X' = Y' := congrArg (fun p : ↥(subgroupLie E G L) × (L ⧸ K) => p.1) iv
    have kk := congrArg (fun p : ↥(subgroupLie E G L) × (L ⧸ K) => p.2) iv
    exact Prod.ext (Subtype.ext (congrArg (fun u : ↥(subgroupLie E G L) => u.val) ee)) kk
  refine ⟨D,V,W,U,a,b,c,hD,A.subgroup_manifold,A.subgroup_lieGroup,hinc,
    B.quotient_manifold,Q.quotient_manifold,B.smooth_projection,hπ,
    B.local_section,Q.local_section,g,dg,?_,?_⟩
  · intro X a x hx
    rw [ag,← (graph _ _).mp hx]
  · have onto : Function.Surjective g := by
      intro y
      obtain ⟨z,rfl⟩ : ∃ z : G, QuotientGroup.mk z = y := Quotient.exists_rep y
      obtain ⟨u,v,_,_,dec⟩ := globalProduct hG L hL e graph hol di span z
      exact ⟨(u z,QuotientGroup.mk (v z)),(ag _ _).trans
        (congrArg (QuotientGroup.mk : G → G ⧸ K.map L.subtype) dec.self_of_nhds)⟩
    let b₀ := Equiv.ofBijective g ⟨inject,onto⟩
    refine ⟨b₀.symm,?_,b₀.symm_apply_apply,b₀.apply_symm_apply⟩
    intro y
    obtain ⟨s,hs,sec⟩ := Q.local_section y
    obtain ⟨u,v,du,dv,dec⟩ := globalProduct hG L hL e graph hol di span (s y)
    have dv' : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ v (s y) := subgroupMapAt A dv
    have dρ : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,W) ∞
        (fun z => (QuotientGroup.mk (v z) : L ⧸ K)) (s y) :=
      (B.smooth_projection _).comp (s y) dv'
    have dloc : ContMDiffAt 𝓘(ℝ,U) ((𝓘(ℝ,D)).prod 𝓘(ℝ,W)) ∞
        (fun q => (u (s q),QuotientGroup.mk (v (s q)))) y :=
      (du.comp y hs).prodMk (dρ.comp y hs)
    apply dloc.congr_of_eventuallyEq
    filter_upwards [sec,hs.continuousAt.eventually dec] with q hq eq
    apply inject
    exact (b₀.apply_symm_apply q).trans ((ag _ _).trans
      ((congrArg (QuotientGroup.mk : G → G ⧸ K.map L.subtype) eq).trans hq)).symm

/-- Exact reduction to the spanning property of a maximal compact Lie
algebra. The missing Lie-theoretic spanning claim is isolated on the
left. The right includes the normalized exponential graph, the real
differential, the direct-sum assertion and all homogeneous quotients. -/
theorem cartanCosetDiffeomorphisms_iff_spanning
    (hG : IsComplexReductive E G) (L : Subgroup G) (hL : IsMaximalCompact L) :
    CompactSpans E L ↔
      (∀ K : Subgroup L, IsClosed (K : Set L) → HasCartanCosetDiffeomorphism E L K) ∧
      ∃ e : ExpChart G E,
        (∀ X g, ExpGraph E G X g ↔ e.exp X = g) ∧
        (∀ X, chartD E E e.exp 0 X = X) ∧
        (compactLie e L hL.1 : Set E) = subgroupLie E G L ∧
        Disjoint (compactLie e L hL.1) (imaginary (compactLie e L hL.1)) ∧
        (compactLie e L hL.1 ⊔ imaginary (compactLie e L hL.1) = ⊤) ∧
        (∀ X a, Function.Bijective (differential e L hL.1 X a)) ∧
        (∀ Y A : compactLie e L hL.1,
          differential e L hL.1 0 1 (Y,A) = Complex.I • (Y : E) + (A : E)) := by
  constructor
  · intro hs
    obtain ⟨e,graph,tan,_,_⟩ := regularChart hG
    have hm : ∀ K : Subgroup G, L ≤ K → IsCompact (K : Set G) → K = L :=
      fun K h₁ h₂ => le_antisymm (hL.2 K h₂ h₁) h₁
    obtain ⟨r,v⟩ := transportedRange e L hL.1 hm
    have rank := fullRank hG L hL e graph hs
    refine ⟨cartanSmoothPair hG L hL hs,e,graph,tan,
      cartanCompactLieCoe hG e graph L hL.1,cartanCompactLieDisjoint hG e graph L hL,
      ?_,rank,v⟩
    rw [← (r 0 1).2.1]
    exact LinearMap.range_eq_top.mpr (rank 0 1).2
  · rintro ⟨_,e,_,_,hd,_,_,b,d⟩ Z
    obtain ⟨⟨X,A⟩,eq⟩ := (b 0 1).2 Z
    refine ⟨X.val,?_,A.val,?_,(d X A).symm.trans eq⟩
    · rw [← hd]
      exact X.property
    · rw [← hd]
      exact A.property

end ComplexFiberBundle.Algebra.LieGroups
end
