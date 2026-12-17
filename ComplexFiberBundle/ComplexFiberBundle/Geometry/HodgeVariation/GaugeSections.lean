import ComplexFiberBundle.Geometry.HodgeVariation.GaugeCore
import ComplexFiberBundle.Geometry.HodgeVariation.GaugeJetLimit
import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicBaseChange
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
open LieAlgebra
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.GaugeIso

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {j : CurveAtlas X ι} {A : ℕ → ι → ℂ → E}

/-- A family of vector valued holomorphic functions on varying coordinate
domains with joint limits of the changes of frame and base coordinate. -/
structure MovingSections (j : CurveAtlas X ι) (A : ℕ → ι → ℂ → E) : Prop where
  hol : ∀ i z, z ∈ (j.e i).target → ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 z,
    DifferentiableAt ℂ (A p.1 i) p.2
  glue : ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source →
    ∃ (φ : ℕ × ℂ → ℂ) (T : ℕ × ℂ → E →L[ℂ] E) (b : E →L[ℂ] E),
      Tendsto φ (atTop ×ˢ 𝓝 (j.e i x)) (𝓝 (j.e k x)) ∧
      Tendsto T (atTop ×ˢ 𝓝 (j.e i x)) (𝓝 b) ∧
      ∀ᶠ p in atTop ×ˢ 𝓝 (j.e i x), A p.1 i p.2 = T p (A p.1 k (φ p))

theorem MovingSections.scaled (h : MovingSections j A) {m : ℕ → ℕ} (hm : StrictMono m)
    (r : ℕ → ℝ) : MovingSections j (fun n i z => (r n : ℂ) • A (m n) i z) := by
  constructor
  · intro i z hz
    filter_upwards [(hm.tendsto_atTop.prodMap tendsto_id).eventually (h.hol i z hz)]
      with p hp
    exact hp.const_smul _
  · intro i k x hi hk
    obtain ⟨φ,T,b,hφ,hT,ht⟩ := h.glue i k x hi hk
    let f := Prod.map m (id : ℂ → ℂ)
    have hf : Tendsto f (atTop ×ˢ 𝓝 (j.e i x)) (atTop ×ˢ 𝓝 (j.e i x)) :=
      hm.tendsto_atTop.prodMap tendsto_id
    refine ⟨φ ∘ f,T ∘ f,b,hφ.comp hf,hT.comp hf,?_⟩
    filter_upwards [hf.eventually ht] with p hp
    change (r p.1 : ℂ) • A (f p).1 i (f p).2 = T (f p) ((r p.1 : ℂ) • A (f p).1 k (φ (f p)))
    rw [hp,map_smul]

theorem finite_cores [CompactSpace X] (j : CurveAtlas X ι) :
    ∃ (s : Finset X) (a : ↥s → ι) (K : ↥s → Set ℂ),
      (∀ k, IsCompact (K k)) ∧ (∀ k, K k ⊆ (j.e (a k)).target) ∧
      ∀ x, ∃ k, x ∈ (j.e (a k)).source ∧ j.e (a k) x ∈ interior (K k) := by
  classical
  choose a ha using j.cover
  have h (x : X) : ∃ r : ℝ, 0 < r ∧ closedBall (j.e (a x) x) r ⊆ (j.e (a x)).target :=
    nhds_basis_closedBall.mem_iff.mp
      ((j.e (a x)).open_target.mem_nhds ((j.e (a x)).map_source (ha x)))
  choose r hr hs using h
  let K (x : X) := closedBall (j.e (a x) x) (r x)
  let U (x : X) := (j.e (a x)).source ∩ j.e (a x) ⁻¹' interior (K x)
  have hu (x : X) (_ : x ∈ (univ : Set X)) : U x ∈ 𝓝 x :=
    inter_mem ((j.e (a x)).open_source.mem_nhds (ha x))
      (((j.e (a x)).continuousAt (ha x)).preimage_mem_nhds
        (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr
          (closedBall_mem_nhds _ (hr x)))))
  obtain ⟨s,_,hcov⟩ := isCompact_univ.elim_nhds_subcover U hu
  refine ⟨s,fun i => a i,fun i => K i,fun _ => isCompact_closedBall _ _,fun i => hs i,?_⟩
  intro x
  obtain ⟨y,hy,hx⟩ := mem_iUnion₂.mp (hcov (mem_univ x))
  exact ⟨⟨y,hy⟩,hx⟩

variable {I : Type*} {a : I → ι} {K : I → Set ℂ}

theorem MovingSections.continuous_tail (h : MovingSections j A)
    (i : ι) {D : Set ℂ} (hK : IsCompact D) (hd : D ⊆ (j.e i).target) :
    ∀ᶠ n in atTop, ContinuousOn (A n i) D := by
  obtain ⟨_,_,hs,_,ht⟩ := compact_tail_bound hK
    (fun n z _ => DifferentiableAt ℂ (A n i) z)
    (fun _ _ _ _ _ h => h) (fun z hz => ⟨0,h.hol i z (hd hz)⟩)
  exact ht.mono fun _ hn z hz => (hn z (hs hz)).continuousAt.continuousWithinAt

/-- An eventual bound on a finite cover propagates to arbitrary
coordinate neighborhoods by the convergent moving frame changes. -/
theorem MovingSections.local_bound (h : MovingSections j A)
    (hcov : ∀ x, ∃ k, x ∈ (j.e (a k)).source ∧ j.e (a k) x ∈ interior (K k))
    {M : ℝ} (hm : ∀ᶠ n in atTop, ∀ k z, z ∈ K k → ‖A n (a k) z‖ ≤ M)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    ∃ N : ℝ, ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 z,
      DifferentiableAt ℂ (A p.1 i) p.2 ∧ ‖A p.1 i p.2‖ ≤ N := by
  let x := (j.e i).symm z
  obtain ⟨k,hk,hx⟩ := hcov x
  obtain ⟨φ,T,b,hφ,hT,ht⟩ := h.glue i (a k) x ((j.e i).map_target hz) hk
  have he : j.e i x = z := (j.e i).right_inv hz
  rw [he] at hφ hT ht
  have hK : ∀ᶠ p in atTop ×ˢ 𝓝 z, φ p ∈ K k :=
    hφ.eventually (show ∀ᶠ w in 𝓝 (j.e (a k) x), w ∈ K k from
      mem_interior_iff_mem_nhds.mp hx)
  refine ⟨(‖b‖ + 1) * M,?_⟩
  filter_upwards [h.hol i z hz,ht,hK,hT.norm.eventually
    (gt_mem_nhds (show ‖b‖ < ‖b‖ + 1 by linarith)),tendsto_fst.eventually hm]
    with p hd hp hh hb hn
  refine ⟨hd,?_⟩
  rw [hp]
  exact ((T p).le_opNorm _).trans (mul_le_mul (le_of_lt hb) (hn k _ hh)
    (norm_nonneg _) (by positivity))

theorem tendsto_apply_linear {Y : Type*} {p : Filter Y}
    {T : Y → E →L[ℂ] E} {b : E →L[ℂ] E} {u : Y → E} {v : E}
    (hT : Tendsto T p (𝓝 b)) (hu : Tendsto u p (𝓝 v)) :
    Tendsto (fun y => T y (u y)) p (𝓝 (b v)) := by
  have hc : Continuous (fun q : (E →L[ℂ] E) × E => q.1 q.2) := by fun_prop
  exact (hc.tendsto _).comp (hT.prodMk_nhds hu)

theorem MovingSections.propagate (h : MovingSections j A)
    (hcov : ∀ x, ∃ k, x ∈ (j.e (a k)).source ∧ j.e (a k) x ∈ interior (K k))
    {u : I → ℂ → E} (hc : ∀ k, ContinuousOn (u k) (K k))
    (hu : ∀ k, TendstoUniformlyOn (fun n => A n (a k)) (u k) atTop (K k))
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    ∃ v, Tendsto (fun p : ℕ × ℂ => A p.1 i p.2) (atTop ×ˢ 𝓝 z) (𝓝 v) := by
  let x := (j.e i).symm z
  obtain ⟨k,hk,hx⟩ := hcov x
  obtain ⟨φ,T,b,hφ,hT,ht⟩ := h.glue i (a k) x ((j.e i).map_target hz) hk
  have he : j.e i x = z := (j.e i).right_inv hz
  rw [he] at hφ hT ht
  have hf := uniform_joint_limit (hu k) (hc k) (mem_interior_iff_mem_nhds.mp hx)
  exact ⟨_,(tendsto_apply_linear hT (hf.comp (tendsto_fst.prodMk hφ))).congr'
    (ht.mono fun _ hp => hp.symm)⟩

end ComplexFiberBundle.Geometry.HodgeVariation.GaugeIso
end
