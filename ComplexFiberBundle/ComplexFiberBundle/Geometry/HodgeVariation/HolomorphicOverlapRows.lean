import ComplexFiberBundle.Geometry.HodgeVariation.DiskTransitionDerivative

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
set_option maxHeartbeats 2400000

variable {ι : Type} [Fintype ι]
namespace TrimmedAtlas
variable (T : TrimmedAtlas ι)

/-- All discrepancies holomorphic on overlap interiors. -/
def analyticRows : Submodule ℂ T.Cochains where
  carrier := {u | ∀ i j, DifferentiableOn ℂ (fun z => T.get i j z u) (interior (T.K i j))}
  zero_mem' := by
    simp only [mem_ofPred_eq,map_zero]
    exact fun _ _ => differentiableOn_const _
  add_mem' := by
    intro u v hu hv i j
    simp only [map_add]
    exact (hu i j).add (hv i j)
  smul_mem' := by
    intro c u hu i j
    simp only [map_smul]
    exact (hu i j).const_smul c

theorem analyticRows_closed : IsClosed (T.analyticRows : Set T.Cochains) := by
  apply isClosed_iff_frequently.mpr
  intro u hu
  let S : Set T.Cochains := T.analyticRows
  have : (𝓝[S] u).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (mem_closure_iff_frequently.mpr hu)
  intro i j
  have ht : TendstoUniformlyOn (fun v z => T.get i j z v)
      (fun z => T.get i j z u) (𝓝[S] u) (interior (T.K i j)) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds u hε)] with v hv z hz
    rw [T.get_mem _ _ (interior_subset hz),T.get_mem _ _ (interior_subset hz)]
    refine (ContinuousMap.dist_apply_le_dist _).trans_lt ?_
    exact (dist_le_pi_dist _ _ (i,j)).trans_lt (by rw [dist_comm];exact hv)
  exact ht.tendstoLocallyUniformlyOn.differentiableOn
    (eventually_mem_nhdsWithin.mono fun _ h => h i j) isOpen_interior

instance : CompleteSpace ↥T.analyticRows :=
  @IsClosed.completeSpace_coe _ _ _ _ T.analyticRows_closed

def sample (i j : ι) (z : ℂ) :=
  lookup ((T.read i j).comp T.analyticRows.subtypeL) z

theorem sample_eq (i j : ι) (z : ℂ) (u : ↥T.analyticRows) :
    T.sample i j z u = T.get i j z u.val := by
  unfold get sample lookup
  split <;> rfl

theorem sample_cont (i j : ι) {z : ℂ} (h : z ∈ interior (T.K i j)) :
    ContinuousAt (T.sample i j) z := by
  apply continuous_lookup _ h
  intro u
  change DifferentiableOn ℂ (fun z => T.sample i j z u) _
  simp_rw [sample_eq]
  exact u.property i j

def sourcePiece (i k : ι) : Piece ↥T.analyticRows where
  χ := T.χ i k
  smooth := T.smooth i k
  data := T.sample i k
  bound := by
    refine ⟨1,zero_le_one,fun z hz hs => ?_⟩
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    rw [one_mul,T.sample_eq,T.get_mem _ _ (T.contains i k hz hs)]
    exact (ContinuousMap.norm_coe_le_norm _ _).trans (norm_le_pi_norm u.val (i,k))
  cont := by
    intro u z hz hs
    simp_rw [T.sample_eq]
    have h : ContinuousOn (fun x => T.get i k x u.val) (T.K i k) := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      exact (u.val (i,k)).continuous.congr fun t => (T.get_mem _ _ t.property u.val).symm
    exact (h z (T.contains i k hz hs)).mono_of_mem_nhdsWithin (T.on_support i k z hz hs)
  hol := by
    intro u z hz hs
    simp_rw [T.sample_eq]
    exact (u.property i k).analyticOnNhd isOpen_interior z (T.in_open i k hz hs)

/-- A moving evaluation is norm-continuous only in the interior.
A fourth disk containing a neighborhood of the point supplies all remaining relations. -/
structure Triangle where
  i : ι
  j : ι
  k : ι
  z : ℂ
  hj : z ∈ T.K i j
  hk : z ∈ T.K i k
  inner : T.w i j z ∈ interior (T.K j k)

theorem fill_edges (u : ↥T.analyticRows)
    (hu : ∀ a : T.Triangle, T.jumpMap a.i a.j a.k a.z u.val = 0) :
    u.val ∈ T.cocycles := by
  refine ⟨u.property,fun i j k z hj hk => ?_⟩
  obtain ⟨m,hm⟩ : ∃ m, z ∈ tsupport (T.χ i m) := by
    by_contra! h
    have he (m : ι) : T.χ i m z = 0 := image_eq_zero_of_notMem_tsupport (h m)
    have hx := T.unity i z (T.sub i j hj)
    simp [he] at hx
  have hK := T.contains i m (T.sub i j hj) hm
  have h1 := T.inner_support i j m z hj hm
  have h2 := T.inner_support i k m z hk hm
  obtain ⟨hjk,hw,hg⟩ := T.triple i j k z hj hk
  have h3 : T.w j k (T.w i j z) ∈ interior (T.K k m) := hw.symm ▸ h2
  have e1 : T.jumpMap i j m z u.val = 0 := hu ⟨i,j,m,z,hj,hK,h1⟩
  have e2 : T.jumpMap i k m z u.val = 0 := hu ⟨i,k,m,z,hk,hK,h2⟩
  have e3 : T.jumpMap j k m (T.w i j z) u.val = 0 :=
    hu ⟨j,k,m,_,hjk,interior_subset h1,h3⟩
  simp only [jumpMap,add_apply,sub_apply,
    smul_apply,smul_eq_mul,hw,← hg] at e1 e2 e3 ⊢
  linear_combination e1 - e2 + T.g i j z * e3

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]

def leftRows : Unknown ι B →L[ℂ] T.Cochains := ContinuousLinearMap.pi fun p =>
  ((ContinuousMap.compCLM ℂ ℂ (T.source p.1 p.2)).comp (component p.1)).comp
    (ContinuousLinearMap.fst ℂ _ _)

omit [FiniteDimensional ℂ B] in
theorem leftFormula (u : Unknown ι B) (i j : ι) {z : ℂ} (hz : z ∈ T.K i j) :
    T.get i j z (T.leftRows u) = eval z (u.1 i) := by
  rw [T.get_mem i j hz,eval_mem (T.sub i j hz)]
  rfl

def leftAnalytic : Unknown ι B →L[ℂ] ↥T.analyticRows :=
  T.leftRows.codRestrict T.analyticRows (by
    intro u i j
    have h : interior (T.K i j) ⊆ ball (0:ℂ) 1 := by
      rw [← interior_closedBall' (0:ℂ) 1]
      exact interior_mono (T.sub i j)
    exact ((disk_hol (u.1 i)).mono h).congr (fun _ hz =>
      T.leftFormula u _ _ (interior_subset hz)))

/-- The terms other than the source-coordinate evaluation are compact:
the target-coordinate evaluation factors through an interior disk,
and the variation of the target transition is finite-rank. -/
theorem compact_remainder (D : Unknown ι B →L[ℂ] ↥T.analyticRows)
    (hD : ∀ f, (D (f,0)).val = T.coboundary f) :
    IsCompactOperator (T.leftAnalytic - D : Unknown ι B →L[ℂ] ↥T.analyticRows) := by
  let R := T.leftAnalytic - D
  let L := T.analyticRows.subtypeL.comp R
  let U := ι → DiskAlgebra
  let J := ContinuousLinearMap.inl ℂ U B
  let A := ContinuousLinearMap.inr ℂ U B
  have h1 : IsCompactOperator (L.comp J) := by
    let rows (p : ι × ι) := (T.read p.1 p.2).comp (L.comp J)
    have eq : L.comp J = ContinuousLinearMap.pi rows := rfl
    rw [eq]
    apply compact_pi
    rintro ⟨i,j⟩
    let V := (ContinuousMap.compCLM ℂ ℂ (T.target i j)).comp diskSpace.subtypeL
    have hV : IsCompactOperator V := by
      apply compact_eval (T.coord i j) (fun z => T.inner i j z z.property)
      intro u z
      exact (eval_mem (T.target i j z).property u).symm
    let H := ContinuousLinearMap.mul ℂ _ (T.factor i j)
    let π : U →L[ℂ] DiskAlgebra := ContinuousLinearMap.proj j
    have he : rows (i,j) = H.comp (V.comp π) := by
      apply ContinuousLinearMap.ext
      intro u
      apply ContinuousMap.ext
      intro z
      change (T.leftRows (u,(0:B)) (i,j) z - (D (u,0)).val (i,j) z) = _
      rw [hD]
      change T.leftRows (u,(0:B)) (i,j) z -
        (T.leftRows (u,(0:B)) (i,j) z - H (V (π u)) z) = H (V (π u)) z
      exact sub_sub_cancel _ _
    rw [he]
    exact (hV.comp_clm π).clm_comp H
  let : ProperSpace B := FiniteDimensional.proper ℂ B
  have h2 : IsCompactOperator (L.comp A) :=
    (isCompactOperator_id (E := B)).clm_comp (L.comp A)
  have hL : IsCompactOperator L := by
    let π := ContinuousLinearMap.fst ℂ U B
    let p := ContinuousLinearMap.snd ℂ U B
    have he : (⇑L) = (L.comp J) ∘ π + (L.comp A) ∘ p := by
      funext u
      change L u = L (u.1,0) + L (0,u.2)
      rw [← map_add]
      simp
    rw [he]
    exact (h1.comp_clm π).add (h2.comp_clm p)
  exact hL.codRestrict (fun u => (R u).property) T.analyticRows_closed

end TrimmedAtlas

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
