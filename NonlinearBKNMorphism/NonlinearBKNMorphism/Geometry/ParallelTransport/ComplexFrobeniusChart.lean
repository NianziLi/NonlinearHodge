import NonlinearBKNMorphism.Analysis.ODE.ComplexFlowComposition
import NonlinearBKNMorphism.Geometry.ComplexBundles.SubmersionChart

/-! # Holomorphic flat coordinates obtained by composing horizontal flows -/

noncomputable section

open Set Filter Metric
open scoped Topology BigOperators

namespace NonlinearHodge.PaperGeometry.ComplexODE

variable {ι B V : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

local notation "Controls" => (ι → ℂ)
local notation "Total" => (B × V)

private def unitVector (i : ι) : Controls :=
  Pi.single i (1 : ℂ)

/-- The horizontal lift of a chosen base coordinate vector. -/
def horizontalField (coords : B ≃L[ℂ] Controls)
    (Γ : Total → B →L[ℂ] V) (i : ι) (q : Total) : Total :=
  (coords.symm (unitVector i), Γ q (coords.symm (unitVector i)))

private theorem sum_unitVectors (w : Controls) : (∑ i, w i • unitVector i) = w := by
  ext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp [unitVector, smul_eq_mul]
  · intro i _ h
    simp [unitVector, Pi.single_eq_of_ne h.symm]
  · simp

omit [FiniteDimensional ℂ B] in
private theorem sum_coordinate_vectors (coords : B ≃L[ℂ] Controls) (w : B) :
    (∑ i, coords w i • coords.symm (unitVector i)) = w := by
  apply coords.injective
  simp only [map_sum, map_smul, ContinuousLinearEquiv.apply_symm_apply]
  exact sum_unitVectors (coords w)

omit [FiniteDimensional ℂ B] [FiniteDimensional ℂ V] in
private theorem sum_horizontalFields (coords : B ≃L[ℂ] Controls)
    (Γ : Total → B →L[ℂ] V) (p : Total) (w : B) :
    (∑ i, coords w i • horizontalField coords Γ i p) = (w, Γ p w) := by
  let L := (ContinuousLinearMap.id ℂ B).prod (Γ p)
  calc
    _ = ∑ i, L (coords w i • coords.symm (unitVector i)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact (L.map_smul _ _).symm
    _ = L (∑ i, coords w i • coords.symm (unitVector i)) := (map_sum L _ _).symm
    _ = _ := by rw [sum_coordinate_vectors]; rfl

/-- A local coordinate map carrying the constant horizontal directions
to the original graph of a flat holomorphic splitting. The time variables
are coordinates measured from the specified base point. -/
structure HorizontalGraphChart (Γ : Total → B →L[ℂ] V) (W : Set Total) (p₀ : Total) where
  chart : OpenPartialHomeomorph Total Total
  center : (0, p₀.2) ∈ chart.source
  fixes_center : chart (0, p₀.2) = p₀
  target_inside : chart.target ⊆ W
  forward (q) : q ∈ chart.source → DifferentiableAt ℂ chart q
  backward (q) : q ∈ chart.target → DifferentiableAt ℂ chart.symm q
  base (q) : q ∈ chart.source → (chart q).1 = p₀.1 + q.1
  horizontal (q) : q ∈ chart.source → ∀ u : B,
    fderiv ℂ chart q (u, 0) = (u, Γ (chart q) u)

/-- A flat holomorphic horizontal graph in any finite base dimension
has local flat coordinates, by successively integrating the commuting
horizontal coordinate fields and applying the holomorphic inverse theorem. -/
theorem exists_horizontalGraphChart (coords : B ≃L[ℂ] Controls) (Γ : Total → B →L[ℂ] V) {W : Set Total}
    (oW : IsOpen W) {p₀ : Total} (hp : p₀ ∈ W)
    (hol : ∀ i, DifferentiableOn ℂ (horizontalField coords Γ i) W)
    (flat : ∀ i j p, p ∈ W →
      fderiv ℂ (horizontalField coords Γ j) p (horizontalField coords Γ i p) =
      fderiv ℂ (horizontalField coords Γ i) p (horizontalField coords Γ j p)) :
    Nonempty (HorizontalGraphChart Γ W p₀) := by
  classical
  choose ε eps_pos G using fun i => exists_autonomousFlow_near oW (hol i) hp
  let F (i : ι) := Classical.choice (G i)
  let l := (Finset.univ : Finset ι).toList
  let ins (q : Total) := (coords q.1, (p₀.1, q.2))
  let D := ins ⁻¹' flowDomain F l
  let Ψ := composeFlows F l ∘ ins
  let q₀ : Total := (0,p₀.2)
  let K : Total →L[ℂ] (Controls × Total) :=
    (coords.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℂ B V)).prod
      ((ContinuousLinearMap.inr ℂ B V).comp (ContinuousLinearMap.snd ℂ B V))
  have dins (q : Total) : HasFDerivAt ins K q := by
    simpa [ins, K] using K.hasFDerivAt.const_add ((0,(p₀.1,0)) : Controls × Total)
  have oU (i : ι) : IsOpen (ball p₀ (ε i / 4)) := isOpen_ball
  obtain ⟨oD', dh, into⟩ := composeFlows_regular F oU oW l
  have cIns : Continuous ins := continuous_iff_continuousAt.mpr fun q => (dins q).continuousAt
  have oD : IsOpen D := oD'.preimage cIns
  have hq₀ : q₀ ∈ D := by
    change (coords 0, p₀.1, p₀.2) ∈ flowDomain F l
    rw [map_zero, Prod.mk.eta]
    exact (composeFlows_at_zero F l hp (fun i _ => mem_ball_self (by have := eps_pos i; positivity))).1
  have fold : DifferentiableOn ℂ Ψ D :=
    dh.comp (fun q _ => (dins q).differentiableAt.differentiableWithinAt) (fun _ h => h)
  have zero (v : V) (hv : ((0 : B), v) ∈ D) : Ψ (0,v) = (p₀.1,v) := by
    change (coords 0,p₀.1,v) ∈ flowDomain F l at hv
    rw [map_zero] at hv
    simpa only [Ψ, Function.comp_apply, ins, map_zero] using composeFlows_eq_of_zero F l hv
  have base (q : Total) (hq : q ∈ D) : (Ψ q).1 = p₀.1 + q.1 := by
    have h := composeFlows_linearProjection F (ContinuousLinearMap.fst ℂ B V)
      (fun i => coords.symm (unitVector i)) (fun _ _ _ => rfl) l hq
    change (Ψ q).1 = p₀.1 + (l.map fun i => coords q.1 i • coords.symm (unitVector i)).sum at h
    simpa only [l, Finset.sum_map_toList, sum_coordinate_vectors] using h
  have time (q : Total) (hq : q ∈ D) (u : B) :
      fderiv ℂ Ψ q (u, 0) = (u, Γ (Ψ q) u) := by
    have hd := dh.differentiableAt (oD'.mem_nhds hq)
    have h := fderiv_comp q hd (dins q).differentiableAt
    change fderiv ℂ Ψ q = _ at h
    rw [h, (dins q).fderiv]
    change fderiv ℂ (composeFlows F l) (ins q) (coords u, 0) = _
    rw [composeFlows_fderiv_time F oU oW hol flat l hq]
    simpa only [l, Finset.sum_map_toList] using! sum_horizontalFields coords Γ (Ψ q) u
  let A := fderiv ℂ Ψ q₀
  have dA : HasFDerivAt Ψ A q₀ := (fold.differentiableAt (oD.mem_nhds hq₀)).hasFDerivAt
  have side : ∀ v : V, A (0,v) = (0,v) := by
    intro v
    let line := fun y : V => ((0 : B), y)
    let inc := ContinuousLinearMap.inr ℂ B V
    have dline : HasFDerivAt line inc p₀.2 := inc.hasFDerivAt
    have near : Ψ ∘ line =ᶠ[𝓝 p₀.2] (fun y : V => (p₀.1,y)) := by
      have path : Continuous line := continuous_const.prodMk continuous_id
      filter_upwards [path.continuousAt (oD.mem_nhds hq₀)] with y hy
      exact zero y hy
    have dconst : HasFDerivAt (fun y : V => (p₀.1,y)) inc p₀.2 := by
      simpa [inc] using inc.hasFDerivAt.const_add ((p₀.1,0) : Total)
    have eq := (dA.comp p₀.2 dline).fderiv.symm.trans (near.fderiv_eq.trans dconst.fderiv)
    exact congrArg (fun L : V →L[ℂ] Total => L v) eq
  have normal (u : B) (v : V) : A (u,v) = (u, Γ p₀ u + v) := by
    have split : ((u,0) + (0,v) : Total) = (u,v) := by simp
    rw [← split, map_add, show A (u,0) = (u, Γ (Ψ q₀) u) from time q₀ hq₀ u, side]
    rw [zero p₀.2 hq₀]
    simp
  have bij : Function.Bijective A := by
    constructor
    · rintro ⟨u,v⟩ ⟨u',v'⟩ h
      rw [normal, normal] at h
      have hu : u = u' := congrArg Prod.fst h
      have hv := congrArg Prod.snd h
      rw [hu] at hv
      exact Prod.ext hu (add_left_cancel hv)
    · rintro ⟨u,v⟩
      exact ⟨(u,v - Γ p₀ u), by rw [normal, add_sub_cancel]⟩
  let e : Total ≃L[ℂ] Total :=
    (LinearEquiv.ofBijective A.toLinearMap bij).toContinuousLinearEquiv
  have smooth : ContDiffAt ℂ 1 Ψ q₀ :=
    ((MultiComplexRegularity.differentiableOn_contDiffOn_complex oD fold).of_le
      (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))).contDiffAt (oD.mem_nhds hq₀)
  obtain ⟨c, hc, eq, dc, di⟩ := Submersion.exists_biholomorphic_chart e smooth dA
  let C := c.restrOpen D oD
  have eqC : (C : Total → Total) = Ψ := eq
  refine ⟨⟨C, ⟨hc,hq₀⟩, (congrFun eqC _).trans (zero _ hq₀), ?_,
    fun q hq => dc q hq.1, fun q hq => di q hq.1, ?_, ?_⟩⟩
  · intro p hp
    have hq := C.map_target hp
    have inW := into (show ins (C.symm p) ∈ flowDomain F l from hq.2)
    change Ψ (C.symm p) ∈ W at inW
    rw [← eqC, C.right_inv hp] at inW
    exact inW
  · intro q hq
    rw [congrFun eqC q]
    exact base q hq.2
  · intro q hq u
    rw [eqC]
    exact time q hq.2 u


omit [FiniteDimensional ℂ B] [FiniteDimensional ℂ V] in
/-- The inverse chart sends each original horizontal vector to a
constant coordinate vector. -/
theorem HorizontalGraphChart.inverse_fderiv_horizontal
    {Γ : Total → B →L[ℂ] V} {W : Set Total} {p₀ : Total}
    (H : HorizontalGraphChart Γ W p₀) {p : Total} (hp : p ∈ H.chart.target) (u : B) :
    fderiv ℂ H.chart.symm p (u, Γ p u) = (u, 0) := by
  let q := H.chart.symm p
  have hq : q ∈ H.chart.source := H.chart.map_target hp
  have eq : H.chart q = p := H.chart.right_inv hp
  have germ : H.chart.symm ∘ H.chart =ᶠ[𝓝 q] id :=
    (show ∀ᶠ r in 𝓝 q, r ∈ H.chart.source from H.chart.open_source.mem_nhds hq).mono
      fun r hr => H.chart.left_inv hr
  have dback : DifferentiableAt ℂ H.chart.symm (H.chart q) := eq ▸ H.backward p hp
  have d := germ.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp q dback (H.forward _ hq), fderiv_id] at d
  have same := congrArg (fun L : Total →L[ℂ] Total => L (u, 0)) d
  change fderiv ℂ H.chart.symm (H.chart q) (fderiv ℂ H.chart q (u, 0)) = (u, 0) at same
  rw [H.horizontal q hq, eq] at same
  exact same


/-- Conversely, in a horizontal graph chart, the lifted constant
coordinate directions have zero bracket. Differentiate the chart
identity in both orders and use symmetry of its second derivative. -/
theorem HorizontalGraphChart.bracketZero
    {Γ : Total → B →L[ℂ] V} {W : Set Total} {p₀ : Total}
    (H : HorizontalGraphChart Γ W p₀) (oW : IsOpen W)
    (hol : ∀ u : B, DifferentiableOn ℂ (fun p => (u, Γ p u)) W)
    {q : Total} (hq : q ∈ H.chart.source) (u v : B) :
    fderiv ℂ (fun p => (v, Γ p v)) (H.chart q) (u, Γ (H.chart q) u) =
      fderiv ℂ (fun p => (u, Γ p u)) (H.chart q) (v, Γ (H.chart q) v) := by
  have oD := H.chart.open_source
  have holChart : DifferentiableOn ℂ H.chart H.chart.source :=
    fun p hp => (H.forward p hp).differentiableWithinAt
  let J := fderiv ℂ H.chart
  have hj : DifferentiableAt ℂ J q :=
    (MultiComplexRegularity.differentiableOn_jacobian oD holChart).differentiableAt (oD.mem_nhds hq)
  have smooth : ContDiffAt ℂ 2 H.chart q :=
    ((MultiComplexRegularity.differentiableOn_contDiffOn_complex oD holChart).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).contDiffAt (oD.mem_nhds hq)
  have sym := smooth.isSymmSndFDerivAt (by simp)
  have dq := (H.forward _ hq).hasFDerivAt
  have hw := oW.mem_nhds (H.target_inside (H.chart.map_source hq))
  have deriv (a b : B) : fderiv ℂ J q (a,0) (b,0) =
      fderiv ℂ (fun p => (b, Γ p b)) (H.chart q) (a, Γ (H.chart q) a) := by
    have germ : (fun p => J p (b,0)) =ᶠ[𝓝 q] (fun p => (b, Γ p b)) ∘ H.chart :=
      (show ∀ᶠ p in 𝓝 q, p ∈ H.chart.source from oD.mem_nhds hq).mono
        fun p hp => H.horizontal p hp b
    let ev := ContinuousLinearMap.apply ℂ Total ((b,0) : Total)
    have evalJ := ev.hasFDerivAt.comp q hj.hasFDerivAt
    have rhs := ((hol b).differentiableAt hw).hasFDerivAt.comp q dq
    have hl := evalJ.fderiv.symm.trans (germ.fderiv_eq.trans rhs.fderiv)
    have atDir := congrArg (fun L : Total →L[ℂ] Total => L (a,0)) hl
    change fderiv ℂ J q (a,0) (b,0) =
      fderiv ℂ (fun p => (b, Γ p b)) (H.chart q) (fderiv ℂ H.chart q (a,0)) at atDir
    rwa [H.horizontal q hq] at atDir
  exact (deriv u v).symm.trans ((sym.eq (u,0) (v,0)).trans (deriv v u))

end NonlinearHodge.PaperGeometry.ComplexODE
