import ComplexFiberBundle.Geometry.HodgeVariation.BlockProjection
import ComplexFiberBundle.Geometry.HodgeVariation.BlockTransfer
import ComplexFiberBundle.Geometry.HodgeVariation.BlockFiber
import ComplexFiberBundle.Geometry.HodgeVariation.SliceNNSection
import ComplexFiberBundle.Geometry.HodgeVariation.FamilyNijenhuis

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Block
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {G E P S ι κ η Z F : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace P] [TopologicalSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {H : Charts G Z η} {e : η} {A : Atlas P E S G ι}
    {U : Set (Coord n)} {c : Coord n → κ → OpenPartialHomeomorph S ℂ}
    {u : Coord n → FixedTensor ι E Z}

/-- A smooth right inverse of the moving projection, with holomorphic
differential in all principal charts, over a neighborhood in the
product of the curve coordinate and the parameter domain. -/
theorem section_exists [FiniteDimensional ℝ E] (ho : IsOpen U)
    (hu : ∀ t ∈ U, stablePair A (c t) H e F (u t))
    (hs : ∀ i t, t ∈ U → ∀ p ∈ (A.c i).target,
      ContDiffAt ℝ ∞ (fun q : Coord n × E => (u q.1).J i q.2) (t,p))
    (hj : ∀ i t, t ∈ U → ∀ p ∈ (A.c i).target, ∀ v w,
      fderiv ℝ (fun s => (u s).J i p) t (Complex.I • v) w =
        (u t).J i p (fderiv ℝ (fun s => (u s).J i p) t v w))
    (hc : ∀ i k t, t ∈ U → ∀ p ∈ (A.c i).target, A.π ((A.c i).symm p) ∈ (c t k).source →
      (∀ᶠ q : Coord n × E in 𝓝 (t,p), A.π ((A.c i).symm q.2) ∈ (c q.1 k).source) ∧
      ContDiffAt ℝ ∞ (fun q : Coord n × E => c q.1 k (A.π ((A.c i).symm q.2))) (t,p) ∧
      DifferentiableAt ℂ (fun s => c s k (A.π ((A.c i).symm p))) t)
    (k : κ) {x : ℂ × Coord n} (ht : x.2 ∈ U) (hz : x.1 ∈ (c x.2 k).target) :
    ∃ σ : ℂ × Coord n → P, ∀ᶠ y in 𝓝 x, SectionAt A u σ y ∧
      y.1 ∈ (c y.2 k).target ∧ A.π (σ y) = (c y.2 k).symm y.1 := by
  obtain ⟨a,ha⟩ := A.sur ((c x.2 k).symm x.1)
  obtain ⟨i,hi⟩ := A.cover a
  let p := (x.2,A.c i a)
  let D := U ×ˢ (A.c i).target
  let J (q : Coord n × E) := (u q.1).J i q.2
  let π (q : Coord n × E) := c q.1 k (A.π ((A.c i).symm q.2))
  let f (q : Coord n × E) := (π q,q.1)
  let K (_ : ℂ × Coord n) := Complex.I • ContinuousLinearMap.id ℝ (ℂ × Coord n)
  have hD : IsOpen D := ho.prod (A.c i).open_target
  have hp : p ∈ D := ⟨ht,(A.c i).map_source hi⟩
  have he : A.π ((A.c i).symm p.2) = (c x.2 k).symm x.1 := by
    dsimp only [p]
    rw [(A.c i).left_inv hi,ha]
  have hq : A.π ((A.c i).symm p.2) ∈ (c p.1 k).source := by
    rw [he]
    exact (c x.2 k).map_target hz
  have hfp : f p = x := Prod.ext
    ((congrArg (c x.2 k) he).trans ((c x.2 k).right_inv hz)) rfl
  have hJ : ContDiffOn ℝ ∞ J D := fun q h =>
    (hs i _ h.1 _ h.2).contDiffWithinAt
  have hsq (q : Coord n × E) (h : q ∈ D) (v : Coord n × E) :
      productJ J q (productJ J q v) = -v :=
    productJ_square (fiber_chart (hu _ h.1).1 h.2).1 v
  have hn (q : Coord n × E) (h : q ∈ D) (v w : Coord n × E) :
      nijenhuis (productJ J) q v w = 0 := by
    obtain ⟨C,hm,hh⟩ := (fiber_chart (hu _ h.1).1 h.2).2
    exact nijenhuis_family_of_chart ((hs i _ h.1 _ h.2).differentiableAt (by simp))
      C hm hh (hj i _ h.1 _ h.2) v w
  have hks (q : ℂ × Coord n) (_ : q ∈ (univ : Set (ℂ × Coord n))) (v : ℂ × Coord n) :
      K q (K q v) = -v := by
    change Complex.I • Complex.I • v = -v
    rw [smul_smul,Complex.I_mul_I,neg_one_smul]
  have hkn (q : ℂ × Coord n) (_ : q ∈ (univ : Set (ℂ × Coord n))) (v w : ℂ × Coord n) :
      nijenhuis K q v w = 0 := by simp [nijenhuis,K]
  obtain ⟨hmem,hd,hparam⟩ := hc i k _ hp.1 _ hp.2 hq
  have hsur : Function.Surjective (fderiv ℝ f p) :=
    projection_surjective (π := π) (q := p) (hd.differentiableAt (by simp)) hparam
      ((hu _ hp.1).2.1 i k _ hp.2 hq).2.1
  have hf : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ f q ∧
      ∀ v, fderiv ℝ f q (productJ J q v) = K (f q) (fderiv ℝ f q v) := by
    filter_upwards [hD.mem_nhds hp,hmem] with q h hm
    obtain ⟨_,hs',ht'⟩ := hc i k _ h.1 _ h.2 hm
    exact ⟨hs'.prodMk contDiffAt_fst,fun v =>
      projection_linear (π := π) (q := q) (J := J q) (hs'.differentiableAt (by simp)) ht'
        ((hu _ h.1).2.1 i k _ h.2 hm).2.2 v⟩
  obtain ⟨C,hm,hh⟩ := (fiber_chart (hu _ hp.1).1 hp.2).2
  obtain ⟨_,⟨d⟩⟩ := chart_model n C hm (hh _ hm).1 (hh _ hm).2.1
  obtain ⟨_,⟨b⟩⟩ := model_equiv (LinearEquiv.refl ℝ (ℂ × Coord n))
  obtain ⟨g,hgp,hg⟩ := localSection d b hD hp (productJ_contDiffOn hJ)
    hsq hn isOpen_univ (mem_univ (f p)) (J := productJ J) (K := K)
    contDiffOn_const hks hkn hf hsur
  rw [hfp] at hgp hg
  have hgc : ContinuousAt g x := hg.self_of_nhds.2.2.1.continuousAt
  have hgc' : Tendsto g (𝓝 x) (𝓝 p) := by rw [← hgp]; exact hgc
  have hne : ∀ᶠ y in 𝓝 x, A.π ((A.c i).symm (g y).2) ∈ (c (g y).1 k).source :=
    hgc'.eventually hmem
  refine ⟨(A.c i).symm ∘ (Prod.snd ∘ g),?_⟩
  filter_upwards [hg,hne] with y hy hmy
  obtain ⟨hgy,hfy,hgs,hdg⟩ := hy
  have ht' : (g y).1 = y.2 := congrArg Prod.snd hfy
  have hz' : c (g y).1 k (A.π ((A.c i).symm (g y).2)) = y.1 := congrArg Prod.fst hfy
  have hy' : y.2 ∈ U := ht' ▸ hgy.1
  rw [ht'] at hz' hmy
  refine ⟨section_of_one_chart (i := i) (g := Prod.snd ∘ g) (hu _ hy').1
      hgy.2 hgs.snd ?_,hz' ▸ (c y.2 k).map_source hmy,?_⟩
  · intro w
    have hder : HasFDerivAt (Prod.snd ∘ g)
        ((ContinuousLinearMap.snd ℝ (Coord n) E).comp (fderiv ℝ g y)) y :=
      (ContinuousLinearMap.snd ℝ (Coord n) E).hasFDerivAt.comp y
        (hgs.differentiableAt (by simp)).hasFDerivAt
    rw [hder.fderiv]
    have hem := congrArg Prod.snd (hdg w)
    rw [productJ_apply] at hem
    change (fderiv ℝ g y (Complex.I • w)).2 =
      (u y.2).J i (g y).2 (fderiv ℝ g y w).2
    rw [← ht']
    exact hem
  · exact ((c y.2 k).left_inv hmy).symm.trans (congrArg (c y.2 k).symm hz')

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Block
end
