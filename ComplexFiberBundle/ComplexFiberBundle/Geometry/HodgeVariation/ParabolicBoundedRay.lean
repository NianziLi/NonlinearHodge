import ComplexFiberBundle.Geometry.HodgeVariation.CartanCocharacter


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
open private triangular higher bracketSelf bracketAdd bracketSub orbitContinuous from
  ComplexFiberBundle.Algebra.LieGroups.BoundedConjugationFixesRayClass

namespace ComplexFiberBundle.Algebra.LieGroups.Ray


variable {G E : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [T2Space G]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  (c : ExpChart G E)

variable {ι : Type*}

private def converges (l : Filter ι) (T : ι → E →L[ℂ] E) : Submodule ℂ E where
  carrier := {v | ∃ u, Tendsto (fun i => T i v) l (𝓝 u)}
  zero_mem' := ⟨0,by simp only [map_zero]; exact tendsto_const_nhds⟩
  add_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b, by simp only [map_add]; exact ha.add hb⟩
  smul_mem' := by
    rintro z x ⟨a,ha⟩
    exact ⟨z • a,by simp only [map_smul]; exact tendsto_const_nhds.smul ha⟩

private abbrev V (A : E) (r : ℝ) := (c.ad A).eigenspace (r:ℂ)

private def scaled (B : E) (q : ℤ) (z : ι → ℂ) (T : ι → E →L[ℂ] E) (i : ι) :
    E →L[ℂ] E := (T i).comp (z i ^ (-q) • c.Ad (character c B (z i)))

private theorem high_limit (A B : E) (m : ℝ → ℤ)
    (hmono : StrictMonoOn m (insert 0 {r : ℝ | V c A r ≠ ⊥}))
    (hm : ∀ r : ℝ, V c A r ≤ (c.ad B).eigenspace (m r:ℂ))
    (l : Filter ι) (z : ι → ℂ) (hz : Tendsto z l (𝓝[≠] 0))
    (T : ι → E →L[ℂ] E) (ht : ∀ v, v ∈ converges l T)
    (r : ℝ) (hr : V c A r ≠ ⊥) :
    V c A r ⊔ higher (V c A) r ≤ converges l (scaled c B (m r) z T) := by
  have h (s : ℝ) (hs : r ≤ s) :
      V c A s ≤ converges l (scaled c B (m r) z T) := by
    by_cases hs' : V c A s = ⊥
    · rw [hs']
      exact bot_le
    have h₁ : m r ≤ m s := hmono.monotoneOn (Or.inr hr) (Or.inr hs') hs
    have h₂ : 0 ≤ -m r + m s := by omega
    intro x hx
    obtain ⟨u,hu⟩ := ht x
    have hp : Tendsto (fun i => (z i)^(-m r + m s)) l (𝓝 ((0:ℂ)^(-m r + m s))) :=
      ((continuousAt_id.zpow₀ _ (Or.inr h₂)).tendsto).comp
        (hz.mono_right nhdsWithin_le_nhds)
    refine ⟨_,(hp.smul hu).congr' ?_⟩
    filter_upwards [hz.eventually self_mem_nhdsWithin] with i hi
    have hi' : z i ≠ 0 := hi
    change z i ^ (-m r + m s) • T i x =
      T i (z i ^ (-m r) • c.Ad (character c B (z i)) x)
    rw [line_action c B x (m s) (Module.End.mem_eigenspace_iff.mp (hm s hx)) hi',
      smul_smul,map_smul,zpow_add₀ hi']
  exact sup_le (h r le_rfl) (iSup_le fun s => iSup_le fun hs => h s hs.le)

private def orbit (B : E) (g : G) (z : ℂ) :=
  character c B z * g * (character c B z)⁻¹

def RayBounded (A : E) (g : G) : Prop := IsCompact (closure
  ((fun t : ℝ => c.exp ((-t) • A) * g * c.exp (t • A)) '' Ici (0:ℝ)))

private theorem transport_limit (K : Subgroup G) (hK : IsCompact (K : Set G))
    (A : E) (hA : A ∈ pSpace c K) (B : E) (m : ℝ → ℤ)
    (hmono : StrictMonoOn m (insert 0 {r : ℝ | V c A r ≠ ⊥}))
    (hm : ∀ r : ℝ, V c A r ≤ (c.ad B).eigenspace (m r:ℂ))
    (l : Filter ι) (z : ι → ℂ) (hz : Tendsto z l (𝓝[≠] 0))
    (T : ι → E →L[ℂ] E) (ht : ∀ v, v ∈ converges l T)
    (g : G) (hg : RayBounded c A g) :
    ∀ v, v ∈ converges l (fun i => (T i).comp (c.Ad (orbit c B g (z i)))) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := realWeightDecomposition c K hK A hA
  have tri := triangular c A (V c A) h₁ h₂ h₃ h₄ g _ hg
    (fun t ht => subset_closure ⟨t,ht,rfl⟩)
  let W := converges l (fun i => (T i).comp (c.Ad (orbit c B g (z i))))
  have he : (⨆ r : ℝ, V c A r) ≤ W := by
    apply iSup_le
    intro r
    by_cases hr : V c A r = ⊥
    · rw [hr]
      exact bot_le
    intro v hv
    obtain ⟨u,hu⟩ := high_limit c A B m hmono hm l z hz T ht r hr (tri r v hv)
    refine ⟨u,hu.congr' ?_⟩
    filter_upwards [hz.eventually self_mem_nhdsWithin] with i hi
    change T i (z i ^ (-m r) • c.Ad (character c B (z i)) (c.Ad g v)) =
      T i (c.Ad (orbit c B g (z i)) v)
    rw [orbit,ExpChart.Ad_mul,ExpChart.Ad_mul,
      action_inverse c B v (m r) (Module.End.mem_eigenspace_iff.mp (hm r hv)) hi,
      map_smul,map_smul,map_smul,map_smul]
  intro v
  apply he
  change v ∈ ⨆ r : ℝ, (c.ad A).eigenspace (r:ℂ)
  rw [h₁]
  exact Submodule.mem_top

private theorem ray_inverse (A : E) (g : G) (hg : RayBounded c A g) :
    RayBounded c A g⁻¹ := by
  let S := (fun t : ℝ => c.exp ((-t) • A) * g * c.exp (t • A)) '' Ici (0:ℝ)
  have hi : IsCompact (Inv.inv '' closure S) :=
    (show IsCompact (closure S) from hg).image continuous_inv
  refine hi.of_isClosed_subset isClosed_closure (closure_minimal ?_ hi.isClosed)
  rintro _ ⟨t,ht,rfl⟩
  refine ⟨_,subset_closure (show _ ∈ S from ⟨t,ht,rfl⟩),?_⟩
  simp only [neg_smul,expMinus,mul_inv_rev,inv_inv,mul_assoc]

private theorem orbit_limit [ConnectedSpace G] (ss : SemisimpleGroup G)
    (K : Subgroup G) (hK : IsCompact (K : Set G))
    (A : E) (hA : A ∈ pSpace c K) (B : E) (m : ℝ → ℤ)
    (hmono : StrictMonoOn m (insert 0 {r : ℝ | V c A r ≠ ⊥}))
    (hm : ∀ r : ℝ, V c A r ≤ (c.ad B).eigenspace (m r:ℂ))
    (hc : ContinuousOn (character c B) ({0}ᶜ : Set ℂ))
    (g : G) (hg : RayBounded c A g) :
    InParabolic (character c B) g := by
  let f := orbit c B g
  have hf : ContinuousOn f ({0}ᶜ : Set ℂ) := (hc.mul continuousOn_const).mul hc.inv
  apply group_limit c ss f hf
  let l := 𝓝[≠] (0:ℂ)
  let p := l ×ˢ l
  let T := fun q : ℂ × ℂ => c.Ad (f q.1)
  have ht : ∀ x, x ∈ converges p T :=
    transport_limit c K hK A hA B m hmono hm p Prod.fst tendsto_fst
      (fun _ => ContinuousLinearMap.id ℂ E) (fun x => ⟨x,tendsto_const_nhds⟩) g hg
  intro v
  obtain ⟨u,hu⟩ := transport_limit c K hK A hA B m hmono hm p Prod.snd tendsto_snd
    T ht g⁻¹ (ray_inverse c A g hg) v
  let F := fun q : ℂ × ℂ => c.Ad (f q.1 * (f q.2)⁻¹) v
  have he : Tendsto F p (𝓝 u) := by
    apply hu.congr'
    filter_upwards with q
    change c.Ad (f q.1) (c.Ad (orbit c B g⁻¹ q.2) v) = _
    simp only [F,f,orbit,mul_inv_rev,inv_inv,mul_assoc,ExpChart.Ad_mul]
  have hd : Tendsto (fun z : ℂ => (z,z)) l p := tendsto_id.prodMk tendsto_id
  have hl : Tendsto (fun _ : ℂ => v) l (𝓝 u) := by
    simpa only [Function.comp_def,F,mul_inv_cancel,ExpChart.Ad_one] using he.comp hd
  have h : v = u := tendsto_nhds_unique tendsto_const_nhds hl
  rw [← h] at he
  exact he

/-- The proper parabolic is determined by the ray, simultaneously for
all group elements with bounded conjugacy ray. -/
theorem parabolic_of_bounded_ray [ConnectedSpace G] (ss : SemisimpleGroup G)
    (K : Subgroup G) (hK : IsCompact (K : Set G)) (hs : Spans c K) (hd : Direct c K)
    (L : LieCharts G) (hl : CompatibleExponential c L)
    (A : E) (hA : A ∈ pSpace c K) (hne : A ≠ 0) :
    ∃ χ : ℂ → G, Cocharacter L χ ∧
      (∃ g : G, ¬ InParabolic χ g) ∧ ∀ g : G, RayBounded c A g → InParabolic χ g := by
  obtain ⟨d,B,m,_,_,_,hp,hzero,hmono,hm⟩ :=
    integral_direction c K hK A hA 0 1 one_pos
  have hχ := line_character c B hp L hl
  refine ⟨character c B,hχ,?_,?_⟩
  · obtain ⟨r,hr,v,hv,he⟩ := negative_direction c ss K hK hs hd A hA hne
    have hw : v ∈ V c A r := Module.End.mem_eigenspace_iff.mpr he
    have h₁ : V c A r ≠ ⊥ := by
      intro h
      rw [h] at hw
      exact hv (by simpa using hw)
    have hn : m r < 0 := by
      have h := hmono (Or.inr h₁) (Or.inl rfl) hr
      rwa [hzero] at h
    have h₀ : c.ad B A = 0 := by
      have ha : A ∈ V c A 0 := Module.End.mem_eigenspace_iff.mpr
        (by rw [bracketSelf,Complex.ofReal_zero,zero_smul])
      simpa only [hzero,Int.cast_zero,zero_smul] using Module.End.mem_eigenspace_iff.mp (hm 0 ha)
    exact ⟨c.exp v,character_proper c A B h₀ r hr v hv he (m r) hn
      (Module.End.mem_eigenspace_iff.mp (hm r hw))⟩
  · have hc : ContinuousOn (character c B) ({0}ᶜ : Set ℂ) :=
      fun z hz => (hχ.2.2 z hz).1.continuousWithinAt
    exact orbit_limit c ss K hK A hA B m hmono hm hc

end ComplexFiberBundle.Algebra.LieGroups.Ray
end
