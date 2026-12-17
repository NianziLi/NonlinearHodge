import ComplexFiberBundle.Geometry.HodgeVariation.CartanIntegralDirection
import ComplexFiberBundle.Algebra.LieGroups.CentralizingCartanProjection
import ComplexFiberBundle.Geometry.HodgeVariation.FlatConnectionFamilies
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Batteries.Tactic.OpenPrivate


noncomputable section
open Filter Set
open scoped Topology
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NzLean.NonlinearHarmonicMetrics.CartanProductDifferentialRank
open NzLean.NonlinearHarmonicMetrics.BoundedConjugationFixesRayClass
open ComplexFiberBundle.Algebra.LieGroups.IntegralDirection
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open private ExpChart.Ad_one ExpChart.Ad_mul ExpChart.flow_deriv ExpChart.ad_smul
  from ComplexFiberBundle.Algebra.LieGroups.CartanAdjointWeightFlow
open private logOne oneTarget expMinus expNat expContinuous expPath
  from ComplexFiberBundle.Algebra.LieGroups.CartanProductDifferentialRank
open private bracketSelf bracketAdd bracketSub orbitContinuous from
  ComplexFiberBundle.Algebra.LieGroups.BoundedConjugationFixesRayClass

namespace ComplexFiberBundle.Algebra.LieGroups.Ray


variable {G E : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [T2Space G]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  (c : ExpChart G E)

omit [T2Space G] [FiniteDimensional ℂ E] in
theorem ad_skew (X Y : E) : c.ad Y X = - c.ad X Y := by
  have h := bracketSelf c (X+Y)
  rw [bracketAdd,map_add,map_add,bracketSelf,bracketSelf,zero_add,add_zero] at h
  exact eq_neg_of_add_eq_zero_left (by rwa [add_comm])

/-- The no-connected-abelian-normal-subgroup definition of semisimplicity
already excludes an infinitesimal adjoint kernel. -/
theorem ad_zero [ConnectedSpace G] (ss : SemisimpleGroup G) (X : E)
    (hX : ∀ Y, c.ad X Y = 0) : X = 0 := by
  have h : IsLocallyConstant (fun g : G => c.Ad g X) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    have he : ∀ᶠ y in 𝓝 g, g⁻¹ * y ∈ c.exp.target := by
      apply (continuousAt_const.mul continuousAt_id).eventually
      apply c.exp.open_target.mem_nhds
      rw [Pi.mul_apply,id_eq,inv_mul_cancel]
      exact oneTarget c
    filter_upwards [he] with y hy
    let Y := c.exp.symm (g⁻¹ * y)
    have hk := action_eigen c Y X 0 (by rw [ad_skew,hX,neg_zero,zero_smul])
    have hm : c.exp Y = g⁻¹ * y := c.exp.right_inv hy
    rw [hm,Complex.exp_zero,one_smul] at hk
    calc
      _ = c.Ad (g * (g⁻¹ * y)) X := by rw [mul_inv_cancel_left]
      _ = _ := by rw [ExpChart.Ad_mul,hk]
  let H : Subgroup G := {
    carrier := range (fun t : ℝ => c.exp (t • X))
    one_mem' := ⟨0,by simp only [zero_smul,c.exp_zero]⟩
    mul_mem' := by
      rintro a b ⟨t,rfl⟩ ⟨s,rfl⟩
      exact ⟨t+s,c.exp_add X t s⟩
    inv_mem' := by
      rintro a ⟨t,rfl⟩
      exact ⟨-t,by simp only [neg_smul,expMinus]⟩ }
  have hz : H ≤ Subgroup.center G := by
    rintro a ⟨t,rfl⟩
    apply Subgroup.mem_center_iff.mpr
    intro g
    have hg : c.Ad g X = X := by
      simpa only [ExpChart.Ad_one] using h.apply_eq_of_preconnectedSpace g 1
    have hm := ((c.Ad g).restrictScalars ℝ).map_smul t X
    change c.Ad g (t • X) = t • c.Ad g X at hm
    have he := exp_conjugate c g (t • X)
    rw [hm,hg] at he
    exact mul_inv_eq_iff_eq_mul.mp he.symm
  have ht := ss H (Subgroup.normal_of_le_center hz) (isPreconnected_range (expPath c X))
    (fun a b _ hb => Subgroup.mem_center_iff.mp (hz hb) a)
  have he : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), t • X ∈ c.exp.source := by
    apply (continuousAt_id.smul continuousAt_const).eventually
    exact c.exp.open_source.mem_nhds (by change (0:ℝ) • X ∈ c.exp.source; rw [zero_smul]; exact c.zero_mem)
  obtain ⟨t,h₁,h₂⟩ := ((he.filter_mono (nhdsWithin_le_nhds (s := ({0}:Set ℝ)ᶜ))).and
    self_mem_nhdsWithin).exists
  have ht' : c.exp (t • X) = 1 := ht _ ⟨t,rfl⟩
  have h₀ : t • X = 0 := c.exp.injOn h₁ c.zero_mem (by rw [ht',c.exp_zero])
  exact (smul_eq_zero.mp h₀).resolve_left h₂

private theorem compact_kernel [ConnectedSpace G] (ss : SemisimpleGroup G) :
    ∃ S : Set G, IsCompact S ∧ S ∈ 𝓝 1 ∧ ∀ g ∈ S, (∀ v, c.Ad g v = v) → g = 1 := by
  let U := {u : E | ∀ q : ℂ, q ≠ 0 → ∀ v : E,
    c.Ad (c.exp u) v = q • v → c.ad u v = Complex.log q • v}
  have hu : U ∈ 𝓝 0 := local_log c
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hu
  let B := Metric.closedBall (0:E) (ε/2)
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  refine ⟨c.exp '' B,(isCompact_closedBall _ _).image (expContinuous c),?_,?_⟩
  · rw [← c.exp_zero]
    exact c.exp.image_mem_nhds c.zero_mem (Metric.closedBall_mem_nhds _ (by positivity))
  · rintro _ ⟨u,hu,rfl⟩ h
    have hs : u ∈ U := he (Metric.closedBall_subset_ball (half_lt_self hε) hu)
    have h₀ : u = 0 := by
      apply ad_zero c ss
      intro v
      simpa only [Complex.log_one,zero_smul] using hs 1 one_ne_zero v (by rw [h,one_smul])
    rw [h₀,c.exp_zero]

private theorem punctured (r : ℝ) (hr : 0 < r) :
    IsPreconnected (Metric.ball (0:ℂ) r ∩ ({0}:Set ℂ)ᶜ) := by
  let D := {w : ℂ | w.re < Real.log r}
  have hd : IsPreconnected D :=
    (convex_halfSpace_lt Complex.reLm.isLinear (Real.log r)).isPreconnected
  have he : Complex.exp '' D = Metric.ball (0:ℂ) r ∩ ({0}:Set ℂ)ᶜ := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      refine ⟨?_,Complex.exp_ne_zero _⟩
      rw [Metric.mem_ball,dist_zero_right,Complex.norm_exp,← Real.exp_log hr,Real.exp_lt_exp]
      exact hw
    · rintro ⟨h,h'⟩
      rw [Metric.mem_ball,dist_zero_right] at h
      refine ⟨Complex.log z,?_,Complex.exp_log h'⟩
      change (Complex.log z).re < _
      rw [Complex.log_re]
      exact Real.log_lt_log (norm_pos_iff.mpr h') h
  rw [← he]
  exact hd.image _ Complex.continuous_exp.continuousOn

private abbrev puncture := 𝓝[≠] (0:ℂ)

omit [T2Space G] [FiniteDimensional ℂ E] in
private theorem equality_of_cluster {X : Type*} {l : Filter X} {f : X → G} {g : G}
    (h : MapClusterPt g l f)
    (t : ∀ v : E, Tendsto (fun p => c.Ad (f p) v) l (𝓝 v)) :
    ∀ v, c.Ad g v = v := by
  intro v
  by_contra hne
  obtain ⟨U,V,hu,hv,ha,hb,hUV⟩ := t2_separation hne
  have h₁ : ∀ᶠ x in 𝓝 g, c.Ad x v ∈ U :=
    (orbitContinuous c v).continuousAt.eventually (hu.mem_nhds ha)
  have h₂ : ∀ᶠ x in l, c.Ad (f x) v ∈ V := (t v).eventually (hv.mem_nhds hb)
  obtain ⟨x,hx,hx'⟩ := ((h.frequently h₁).and_eventually h₂).exists
  exact disjoint_left.mp hUV hx hx'

private def gap (f : ℂ → G) (p : ℂ × ℂ) := f p.1 * (f p.2)⁻¹

private theorem small_gap [ConnectedSpace G] (ss : SemisimpleGroup G)
    (f : ℂ → G) (hf : ContinuousOn f ({0}ᶜ : Set ℂ))
    (h : ∀ v : E, Tendsto (fun p => c.Ad (gap f p) v) (puncture ×ˢ puncture) (𝓝 v)) :
    ∃ S : Set G, IsCompact S ∧ (∀ᶠ p in puncture ×ˢ puncture, gap f p ∈ S) ∧
      Tendsto (gap f) (puncture ×ˢ puncture) (𝓝 1) := by
  obtain ⟨S,hs,h₁,hk⟩ := compact_kernel c ss
  have he : ∀ᶠ p in puncture ×ˢ puncture, gap f p ∉ S ∩ (interior S)ᶜ := by
    by_contra h'
    have h'' : ∃ᶠ p in puncture ×ˢ puncture, gap f p ∈ S ∩ (interior S)ᶜ := h'
    obtain ⟨g,⟨hg,hg'⟩,hc⟩ :=
      (hs.inter_right isOpen_interior.isClosed_compl).exists_mapClusterPt_of_frequently h''
    have h0 := hk g hg (equality_of_cluster c hc h)
    apply hg'
    rw [h0]
    exact mem_interior_iff_mem_nhds.mpr h₁
  obtain ⟨U,hU,V,hV,hUV⟩ := Filter.mem_prod_iff.mp he
  obtain ⟨r,hr,hd⟩ := Metric.mem_nhdsWithin_iff.mp (inter_mem hU hV)
  let D := Metric.ball (0:ℂ) r ∩ ({0}:Set ℂ)ᶜ
  have hD : D ∈ puncture := inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hr)) self_mem_nhdsWithin
  have ht : ∀ᶠ p in puncture ×ˢ puncture, gap f p ∈ S := by
    apply Filter.mem_prod_iff.mpr
    refine ⟨D,hD,D,hD,?_⟩
    rintro ⟨z,w⟩ ⟨hz,hw⟩
    let F := fun x => f x * (f w)⁻¹
    have H := (punctured r hr).image F ((hf.mono inter_subset_right).mul continuousOn_const)
    have hs' : F '' D ⊆ interior S ∪ Sᶜ := by
      rintro _ ⟨x,hx,rfl⟩
      by_cases hx' : F x ∈ S
      · refine Or.inl (by
          by_contra ha
          exact hUV (show (x,w) ∈ U ×ˢ V from ⟨(hd hx).1,(hd hw).2⟩) ⟨hx',ha⟩)
      · exact Or.inr hx'
    have hmem : (F '' D ∩ interior S).Nonempty :=
      ⟨1,⟨w,hw,mul_inv_cancel _⟩,mem_interior_iff_mem_nhds.mpr h₁⟩
    have hi := H.subset_left_of_subset_union isOpen_interior hs.isClosed.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) hs' hmem
    change F z ∈ S
    exact interior_subset (hi ⟨z,hz,rfl⟩)
  exact ⟨S,hs,ht,hs.tendsto_nhds_of_unique_mapClusterPt ht
    (fun g hg hc => hk g hg (equality_of_cluster c hc h))⟩

/-- A punctured-disk family in the semisimple group converges as soon
as its relative adjoint values tend to the identity on every vector.
Connectedness of small punctured disks prevents switching sheets. -/
theorem group_limit [ConnectedSpace G] (ss : SemisimpleGroup G)
    (f : ℂ → G) (hf : ContinuousOn f ({0}ᶜ : Set ℂ))
    (h : ∀ v : E, Tendsto (fun p : ℂ × ℂ => c.Ad (f p.1 * (f p.2)⁻¹) v)
      (𝓝[≠] (0:ℂ) ×ˢ 𝓝[≠] (0:ℂ)) (𝓝 v)) :
    ∃ g, Tendsto f (𝓝[≠] (0:ℂ)) (𝓝 g) := by
  obtain ⟨S,hs,hS,ht⟩ := small_gap c ss f hf h
  obtain ⟨U,hU,V,hV,hUV⟩ := Filter.mem_prod_iff.mp hS
  obtain ⟨w,hw⟩ := Filter.nonempty_of_mem hV
  let C := (fun g => g * f w) '' S
  have hc : IsCompact C := hs.image (continuous_id.mul continuous_const)
  have he : ∀ᶠ z in puncture, f z ∈ C := by
    filter_upwards [hU] with z hz
    exact ⟨gap f (z,w), hUV (show (z,w) ∈ U ×ˢ V from ⟨hz,hw⟩),inv_mul_cancel_right _ _⟩
  obtain ⟨g,_,hg⟩ := hc.exists_mapClusterPt_of_frequently he.frequently
  refine ⟨g,?_⟩
  intro W hW
  have hm : ∀ᶠ p in 𝓝 ((1:G),g), p.1 * p.2 ∈ W := by
    apply (continuousAt_fst.mul continuousAt_snd).eventually
    simpa using hW
  rw [nhds_prod_eq] at hm
  obtain ⟨R,hR,N,hN,hRN⟩ := Filter.mem_prod_iff.mp hm
  obtain ⟨A,hA,B,hB,hAB⟩ := Filter.mem_prod_iff.mp (ht hR)
  obtain ⟨a,ha,ha'⟩ := ((hg.frequently (show ∀ᶠ x in 𝓝 g, x ∈ N from hN)).and_eventually hB).exists
  change ∀ᶠ z in puncture, f z ∈ W
  filter_upwards [hA] with z hz
  have hgap : gap f (z,a) ∈ R := hAB (show (z,a) ∈ A ×ˢ B from ⟨hz,ha'⟩)
  have hl : f z * (f a)⁻¹ * f a ∈ W :=
    hRN (show (gap f (z,a),f a) ∈ R ×ˢ N from ⟨hgap,ha⟩)
  rwa [inv_mul_cancel_right] at hl

end ComplexFiberBundle.Algebra.LieGroups.Ray
end


noncomputable section
open Filter Set
open scoped Topology
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NzLean.NonlinearHarmonicMetrics.CartanProductDifferentialRank
open NzLean.NonlinearHarmonicMetrics.BoundedConjugationFixesRayClass
open ComplexFiberBundle.Algebra.LieGroups.IntegralDirection
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open private ExpChart.Ad_one ExpChart.Ad_mul ExpChart.flow_deriv ExpChart.ad_smul
  from ComplexFiberBundle.Algebra.LieGroups.CartanAdjointWeightFlow
open private exchange logOne oneTarget expMinus expNat expContinuous expPath
  from ComplexFiberBundle.Algebra.LieGroups.CartanProductDifferentialRank
open private bracketSelf bracketAdd bracketSub orbitContinuous from
  ComplexFiberBundle.Algebra.LieGroups.BoundedConjugationFixesRayClass

namespace ComplexFiberBundle.Algebra.LieGroups.Ray


variable {G E : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [T2Space G]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  (c : ExpChart G E)

def CompatibleExponential (L : LieCharts G) : Prop :=
  ∀ g : G, DifferentiableAt ℂ (fun x : E => L.coord g (g * c.exp x)) 0

def character (B : E) (z : ℂ) : G := c.exp (Complex.log z • B)

private theorem line_sum (B : E) (z w : ℂ) :
    c.exp ((z+w) • B) = c.exp (z • B) * c.exp (w • B) := by
  rw [add_smul]
  apply exp_add_commuting
  rw [ExpChart.ad_smul,map_smul,bracketSelf,smul_zero,smul_zero]

private theorem line_period (B : E) (hB : c.exp ((2 * (Real.pi:ℂ) * Complex.I) • B) = 1)
    (n : ℤ) : c.exp (((n:ℂ)*(2 * (Real.pi:ℂ) * Complex.I)) • B) = 1 := by
  induction n using Int.induction_on with
  | zero => simp [c.exp_zero]
  | succ n ih =>
    rw [Int.cast_add,Int.cast_one,add_mul,one_mul,line_sum,ih,hB,one_mul]
  | pred n ih =>
    rw [Int.cast_sub,Int.cast_one,sub_eq_add_neg,add_mul,neg_mul,one_mul,line_sum,ih,
      neg_smul,expMinus,hB,inv_one,one_mul]

private theorem line_mul (B : E) (hB : c.exp ((2 * (Real.pi:ℂ) * Complex.I) • B) = 1)
    {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    character c B (z*w) = character c B z * character c B w := by
  have he : Complex.exp (Complex.log (z*w)) = Complex.exp (Complex.log z + Complex.log w) := by
    rw [Complex.exp_add,Complex.exp_log hz,Complex.exp_log hw,Complex.exp_log (mul_ne_zero hz hw)]
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  unfold character
  rw [hn,line_sum,line_period c B hB,mul_one,line_sum]

theorem line_character (B : E) (hB : c.exp ((2 * (Real.pi:ℂ) * Complex.I) • B) = 1)
    (L : LieCharts G) (hl : CompatibleExponential c L) :
    Cocharacter L (character c B) := by
  refine ⟨by simp [character,c.exp_zero],fun _ _ hz hw => line_mul c B hB hz hw,?_⟩
  intro z hz
  let u := fun w : ℂ => Complex.log (w/z) • B
  have h₀ : u z = 0 := by simp [u,div_self hz]
  have hu : DifferentiableAt ℂ u z := by
    exact ((differentiableAt_id.div_const z).clog
      (by simpa only [id_eq,div_self hz] using Complex.one_mem_slitPlane)).smul_const B
  let a := character c B z
  have he : character c B =ᶠ[𝓝 z] fun w => a * c.exp (u w) := by
    filter_upwards [eventually_ne_nhds hz] with w hw
    have h := line_mul c B hB hz (div_ne_zero hw hz)
    rw [mul_div_cancel₀ _ hz] at h
    exact h
  have h₁ : DifferentiableAt ℂ (fun x : E => L.coord a (a * c.exp x)) (u z) := by
    rw [h₀]
    exact hl a
  refine ⟨((continuousAt_const.mul ((expContinuous c).continuousAt.comp hu.continuousAt))).congr he.symm,?_⟩
  exact (h₁.comp z hu).congr_of_eventuallyEq
    (he.mono fun _ h => congrArg (L.coord a) h)

omit [T2Space G] [FiniteDimensional ℂ E] in
theorem line_action (B v : E) (m : ℤ) (h : c.ad B v = (m:ℂ) • v)
    {z : ℂ} (hz : z ≠ 0) : c.Ad (character c B z) v = z^m • v := by
  have he : c.ad (Complex.log z • B) v = ((m:ℂ)*Complex.log z) • v := by
    rw [ExpChart.ad_smul,h,smul_smul,mul_comm]
  have e := action_eigen c _ v _ he
  rwa [Complex.exp_int_mul,Complex.exp_log hz] at e

private theorem neg_weight (K : Subgroup G) (hK : IsCompact (K : Set G))
    (hs : Spans c K) (hd : Direct c K) (A : E) (hA : A ∈ pSpace c K)
    {r : ℝ} {v : E} (hv : v ≠ 0) (he : c.ad A v = (r:ℂ) • v) :
    ∃ w : E, w ≠ 0 ∧ c.ad A w = ((-r:ℝ):ℂ) • w := by
  let V := compactLie c K hK
  let W := imaginary V
  have hz (u : E) (hu : u ∈ V) (hw : u ∈ W) : u = 0 := by
    obtain ⟨x,hx,rfl⟩ := hw
    have hx₀ := hd x hx hu
    change Complex.I • x = 0
    rw [hx₀,smul_zero]
  obtain ⟨x,hx,y,hy,hxy⟩ := hs v
  let z := Complex.I • y
  have hx' : x ∈ V := hx
  have hz' : z ∈ W := ⟨y,hy,rfl⟩
  have ha : c.ad A x ∈ W ∧ c.ad A z ∈ V := by
    obtain ⟨u,hu,rfl⟩ := hA
    exact ⟨(exchange c K hK u hu).1 x hx',(exchange c K hK u hu).2 z hz'⟩
  have cast (w : E) : (r:ℂ) • w = r • w := by
    change algebraMap ℝ ℂ r • w = r • w
    rw [← mul_one (algebraMap ℝ ℂ r), ← Algebra.smul_def, smul_assoc, one_smul]
  have hv' : v = x+z := hxy
  rw [hv',map_add,cast,smul_add] at he
  have he' : c.ad A z - r • x = r • z - c.ad A x := by
    rw [sub_eq_sub_iff_add_eq_add,add_comm (c.ad A z),add_comm (r • z)]
    exact he
  have h₁ : c.ad A z = r • x := by
    apply sub_eq_zero.mp
    apply hz _ (V.sub_mem ha.2 (V.smul_mem r hx'))
    rw [he']
    exact W.sub_mem (W.smul_mem r hz') ha.1
  have h₂ : c.ad A x = r • z := by
    rw [h₁,sub_self] at he'
    exact (sub_eq_zero.mp he'.symm).symm
  refine ⟨x-z,?_,?_⟩
  · intro h
    have e := sub_eq_zero.mp h
    have h0 := hz x hx' (by rwa [e])
    exact hv (by rw [hv',← e,h0,zero_add])
  · rw [map_sub,h₁,h₂,Complex.ofReal_neg,neg_smul,cast,smul_sub,neg_sub]

theorem negative_direction [ConnectedSpace G] (ss : SemisimpleGroup G)
    (K : Subgroup G) (hK : IsCompact (K : Set G))
    (hs : Spans c K) (hd : Direct c K) (A : E) (hA : A ∈ pSpace c K)
    (hne : A ≠ 0) :
    ∃ r : ℝ, r < 0 ∧ ∃ v : E, v ≠ 0 ∧ c.ad A v = (r:ℂ) • v := by
  by_contra h
  apply hne
  apply ad_zero c ss
  intro v
  have hk : (⨆ r : ℝ, (c.ad A).eigenspace (r:ℂ)) ≤ LinearMap.ker (c.ad A) := by
    refine iSup_le fun r x hx => ?_
    rw [Module.End.mem_eigenspace_iff] at hx
    rw [LinearMap.mem_ker]
    by_cases hv : x = 0
    · rw [hv,map_zero]
    rcases lt_trichotomy r 0 with hr | hr | hr
    · exact (h ⟨r,hr,x,hv,hx⟩).elim
    · rw [hx,hr,Complex.ofReal_zero,zero_smul]
    · exact (h ⟨-r,neg_neg_of_pos hr,neg_weight c K hK hs hd A hA hv hx⟩).elim
  rw [(realWeightDecomposition c K hK A hA).1] at hk
  exact hk (Submodule.mem_top)

omit [T2Space G] [FiniteDimensional ℂ E] in
private theorem shear (A v : E) (r : ℝ) (he : c.ad A v = (r:ℂ) • v) :
    c.Ad (c.exp v) A = A - (r:ℂ) • v := by
  have fixed (t : ℝ) : c.Ad (c.exp (t • v)) v = v := by
    have H : c.ad (t • v) v = (0:ℂ) • v := by
      have h : (t:ℂ) • v = t • v := by
        change algebraMap ℝ ℂ t • v = t • v
        rw [← mul_one (algebraMap ℝ ℂ t), ← Algebra.smul_def, smul_assoc, one_smul]
      rw [← h,ExpChart.ad_smul,bracketSelf,smul_zero,zero_smul]
    simpa only [Complex.exp_zero,one_smul] using action_eigen c _ _ _ H
  let F := fun t : ℝ => c.Ad (c.exp (t • v)) A + t • ((r:ℂ) • v)
  have d (t : ℝ) : HasDerivAt F 0 t := by
    have h := (ExpChart.flow_deriv c v A t).add
      ((hasDerivAt_id' t).smul_const ((r:ℂ) • v))
    simpa only [F,ad_skew c A v,he,map_neg,map_smul,fixed,one_smul,neg_add_cancel] using! h
  have H := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
    (fun s => (d s).deriv) 1 0
  apply eq_sub_iff_add_eq.mpr
  simpa only [F,one_smul,zero_smul,c.exp_zero,ExpChart.Ad_one,add_zero] using H

theorem action_inverse (B v : E) (n : ℤ) (hn : c.ad B v = (n:ℂ) • v)
    {z : ℂ} (hz : z ≠ 0) :
    c.Ad ((character c B z)⁻¹) v = z^(-n) • v := by
  unfold character
  rw [← expMinus,← neg_smul]
  have h : c.ad (-Complex.log z • B) v = (((-n:ℤ):ℂ)*Complex.log z) • v := by
    rw [ExpChart.ad_smul,hn,smul_smul,Int.cast_neg,mul_comm,neg_mul,mul_neg]
  rw [action_eigen c _ _ _ h,Complex.exp_int_mul,Complex.exp_log hz]

theorem character_proper (A B : E) (hA : c.ad B A = 0)
    (r : ℝ) (hr : r < 0) (v : E) (hv : v ≠ 0) (he : c.ad A v = (r:ℂ) • v)
    (n : ℤ) (hn : n < 0) (hB : c.ad B v = (n:ℂ) • v) :
    ¬ InParabolic (character c B) (c.exp v) := by
  rintro ⟨g,hg⟩
  let T := fun z : ℂ => character c B z * c.exp v * (character c B z)⁻¹
  have ht : Tendsto (fun z : ℂ => z^(-n)) (𝓝[≠] 0) (𝓝 0) := by
    have hp : 0 < -n := neg_pos.mpr hn
    have hc : ContinuousAt (fun z : ℂ => z^(-n)) 0 := continuousAt_id.zpow₀ (-n) (Or.inr hp.le)
    simpa only [zero_zpow _ hp.ne'] using hc.continuousWithinAt (s := ({0}:Set ℂ)ᶜ) |>.tendsto
  have h : Tendsto (fun z : ℂ => z^(-n) • (A - c.Ad (T z) A)) (𝓝[≠] 0) (𝓝 0) := by
    have ha : Tendsto (fun z => c.Ad (T z) A) (𝓝[≠] 0) (𝓝 (c.Ad g A)) :=
      ((orbitContinuous c A).tendsto g).comp hg
    simpa only [zero_smul] using ht.smul ((tendsto_const_nhds (x := A)).sub ha)
  have H : (r:ℂ) • v = (0:E) := by
    apply tendsto_nhds_unique (tendsto_const_nhds (f := 𝓝[≠] (0:ℂ)))
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : z ≠ 0 := hz
    have h₀ : c.ad B A = ((0:ℤ):ℂ) • A := by rw [hA,Int.cast_zero,zero_smul]
    unfold T
    rw [ExpChart.Ad_mul,ExpChart.Ad_mul,action_inverse c B A 0 h₀ hz',neg_zero,
      zpow_zero,one_smul,shear c A v r he,map_sub,map_smul,line_action c B A 0 h₀ hz',
      zpow_zero,one_smul,line_action c B v n hB hz',sub_sub_cancel,smul_comm (z^(-n)),
      smul_smul (z^(-n)) (z^n),zpow_neg,inv_mul_cancel₀ (zpow_ne_zero _ hz'),one_smul]
  exact hv ((smul_eq_zero.mp H).resolve_left (Complex.ofReal_ne_zero.mpr hr.ne))

end ComplexFiberBundle.Algebra.LieGroups.Ray
end
