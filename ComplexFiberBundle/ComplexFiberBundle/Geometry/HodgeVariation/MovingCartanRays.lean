import ComplexFiberBundle.Analysis.HarmonicMaps.CartanNormalCoordinates
import ComplexFiberBundle.Geometry.HodgeVariation.ParabolicBoundedRay

noncomputable section
open Filter Topology
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open ComplexFiberBundle.Algebra.LieGroups.Ray
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

namespace ComplexFiberBundle.Analysis.HarmonicMaps.Cartan
variable {G E V : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [ConnectedSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {c : ExpChart G E} {K : Subgroup G} {h : TangentMetric c K V}

/-- Interpolate the adjoint bound even when the elements being
conjugated vary with the sequence of escaping Cartan vectors. -/
private theorem movingLine {X : ℕ → E} {A : E} {r : ℕ → ℝ}
    (hX : ∀ n, X n ∈ pSpace c K) (tx : Tendsto X atTop (𝓝 A))
    (tr : Tendsto r atTop atTop) (direct : Direct c K)
    {u : ℕ → G} {g : G} (tu : Tendsto u atTop (𝓝 g)) {C : ℝ}
    (first : ∀ᶠ n in atTop, Controls h C (u n))
    (last : ∀ n, Controls h C (line c (X n) (u n) (X n) (r n))) :
    ∀ t : ℝ, 0 ≤ t → Controls h C (line c A g A t) := by
  intro t ht v
  have l : Tendsto (fun n => c.exp ((-t) • X n)) atTop (𝓝 (c.exp ((-t) • A))) :=
    ((expContinuous c).tendsto _).comp ((tendsto_const_nhds (x := -t)).smul tx)
  have b : Tendsto (fun n => c.exp (t • X n)) atTop (𝓝 (c.exp (t • A))) :=
    ((expContinuous c).tendsto _).comp ((tendsto_const_nhds (x := t)).smul tx)
  have cv : Tendsto (fun n => line c (X n) (u n) (X n) t) atTop (𝓝 (line c A g A t)) :=
    (l.mul tu).mul b
  have ca : Continuous (fun a : G => quad h (c.Ad a v)) :=
    (quadContinuous h).comp ((adContinuous c).clm_apply continuous_const)
  refine le_of_tendsto ((ca.tendsto _).comp cv) ?_
  filter_upwards [tr.eventually (eventually_ge_atTop t),first] with n hn hf
  exact interpolate h direct _ _ (hX n) (hX n) (u n) (r n) C hf (last n) t ht hn v

/-- A uniform endpoint displacement bound for a convergent family
implies bounded conjugation of the limit along the limiting ray. -/
theorem Gauge.movingRay (D : Gauge c K h) {X : ℕ → E} {A : E} {r : ℕ → ℝ}
    (hX : ∀ n, X n ∈ pSpace c K) (tx : Tendsto X atTop (𝓝 A))
    (tr : Tendsto r atTop atTop) {u : ℕ → G} {g : G} (tu : Tendsto u atTop (𝓝 g))
    (R : ℝ) (last : ∀ n, D.F (line c (X n) (u n) (X n) (r n)) ≤ R) :
    RayBounded c A g := by
  let b := max (D.F g + 1) R
  obtain ⟨C,hC⟩ := compactControls h D.direct _ (D.compactSublevel b)
  change ∀ w : G, D.F w ≤ b → Controls h C w at hC
  have idC : Controls h C 1 := hC 1 (by
    rw [D.vanish 1 K.one_mem]
    exact (add_nonneg (D.nonneg g) zero_le_one).trans (le_max_left _ _))
  have first : ∀ᶠ n in atTop, D.F (u n) ≤ b := by
    have t := (D.continuous.tendsto g).comp tu
    exact (t.eventually (gt_mem_nhds (lt_add_one (D.F g)))).mono
      fun _ hn => (le_of_lt hn).trans (le_max_left _ _)
  have cp : ∀ t : ℝ, 0 ≤ t → Controls h C (line c A g A t) := by
    refine movingLine hX tx tr D.direct tu (first.mono (fun i hi => hC _ hi)) ?_
    exact fun n => hC _ ((last n).trans (le_max_right _ _))
  have cm : ∀ t : ℝ, 0 ≤ t → Controls h C (line c A g⁻¹ A t) := by
    refine movingLine hX tx tr D.direct tu.inv ?_ ?_
    · filter_upwards [first] with i hi
      apply hC
      rwa [D.inv]
    · intro n
      apply hC
      rw [← lineInv c,D.inv]
      exact (last n).trans (le_max_right _ _)
  let w : Set.Ici (0 : ℝ) → G := fun t => line c A g A t.val
  have conj (t : Set.Ici (0 : ℝ)) : ∃ v : G, w t = v⁻¹*g*v := by
    refine ⟨c.exp (t.val • A),?_⟩
    simp only [w,line,neg_smul,expMinus c]
  obtain ⟨S,hS⟩ := D.boundOrbit g w conj C idC (fun t => cp _ t.property)
    (fun t => by unfold w; rw [lineInv c]; exact cm _ t.property)
  have sub : (fun t : ℝ => c.exp ((-t) • A) * g * c.exp (t • A)) '' Set.Ici 0 ⊆
      {y : G | D.F y ≤ S} := by
    rintro _ ⟨t,ht,rfl⟩
    exact hS ⟨t,ht⟩
  exact (D.compactSublevel S).of_isClosed_subset isClosed_closure
    (closure_minimal sub (D.compactSublevel S).isClosed)

/-- Displacements along any convergent sequence of based representations
with irreducible limit already control the radial distance, with no
centralizer adjustment. Only the limiting representation must be irreducible. -/
theorem Gauge.irreducibleBound (D : Gauge c K h) (ss : SemisimpleGroup G)
    (L : LieCharts G) (hl : CompatibleExponential c L)
    {Γ : Type*} [Group Γ] (ρ : Γ →* G)
    (irred : ∀ χ : ℂ → G, Cocharacter L χ → (∃ g, ¬ InParabolic χ g) →
      ¬ ∀ γ, InParabolic χ (ρ γ))
    (σ : ℕ → Γ →* G) (conv : ∀ γ, Tendsto (fun n => σ n γ) atTop (𝓝 (ρ γ)))
    (x : ℕ → G) (disp : ∀ γ, ∃ R : ℝ, ∀ n, D.F ((x n)⁻¹ * σ n γ * x n) ≤ R) :
    ∃ R : ℝ, ∀ n, D.F (x n) ≤ R := by
  by_contra hu
  obtain ⟨j,r,X,A,hA,ha,tx,tr,hx⟩ := D.escape x hu
  have tj : Tendsto j atTop atTop := by
    apply tendsto_atTop.2
    intro b
    obtain ⟨M,hM⟩ := ((Set.finite_Iic b).image (fun n => D.F (x n))).bddAbove
    filter_upwards [tr.eventually (eventually_gt_atTop M)] with n hn
    by_contra! hlt
    have hle : D.F (x (j n)) ≤ M := hM ⟨j n,hlt.le,rfl⟩
    rw [(hx n).2.2.2.1] at hle
    exact hn.not_ge hle
  have ne : A ≠ 0 := by
    rintro rfl
    rw [map_zero,norm_zero] at ha
    exact zero_ne_one ha
  obtain ⟨χ,hχ,hproper,hbound⟩ := parabolic_of_bounded_ray c ss K D.compactK
    D.span D.direct L hl A hA ne
  apply irred χ hχ hproper
  intro γ
  apply hbound
  obtain ⟨R,hR⟩ := disp γ
  refine D.movingRay (fun n => (hx n).2.1) tx tr ((conv γ).comp tj) R ?_
  intro n
  obtain ⟨k,hk,ek⟩ := (hx n).2.2.2.2
  have e : (x (j n))⁻¹ * σ (j n) γ * x (j n) =
      k⁻¹ * line c (X n) (σ (j n) γ) (X n) (r n) * k := by
    rw [ek]
    simp only [line,neg_smul,expMinus c,mul_inv_rev,mul_assoc]
  have hb := hR (j n)
  rw [e,D.rightK _ hk,D.leftK _ (K.inv_mem hk)] at hb
  exact hb

end ComplexFiberBundle.Analysis.HarmonicMaps.Cartan
end
