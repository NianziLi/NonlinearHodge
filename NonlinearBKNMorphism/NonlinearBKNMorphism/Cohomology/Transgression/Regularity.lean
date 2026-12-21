import NonlinearBKNMorphism.Cohomology.Transgression.NormalGauge
import NonlinearBKNMorphism.Geometry.Subfibrations.Tangential

open MeasureTheory Filter Topology

/-!
# Differentiation on a compact fiber

Continuity of the time derivative on a short cylinder over a compact
fiber supplies an integrable bound independent of time. The constructions
below use this fact on the pullback of a Hamiltonian and on the moving
density separately. The Hilbert-space coordinates of an entire fiber
need not form a continuous trivialization.
-/

noncomputable section
namespace NonlinearBKNMorphism.Transgression

variable {X : Type*} [TopologicalSpace X]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A family of paths of class C¹ in time near zero, with both value and
time derivative continuous in the parameter. -/
def TimeC1 (f : ℝ → X → V) : Prop :=
  ∃ d : ℝ → X → V, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x : X,
    ContinuousAt (fun p : ℝ × X => f p.1 p.2) (t,x) ∧
    ContinuousAt (fun p : ℝ × X => d p.1 p.2) (t,x) ∧
    HasDerivAt (fun r => f r x) (d t x) t

namespace TimeC1

theorem constant {g : X → V} (hg : Continuous g) : TimeC1 (fun _ => g) :=
  ⟨fun _ _ => 0, Eventually.of_forall fun _ _ =>
    ⟨(hg.comp continuous_snd).continuousAt, continuousAt_const, hasDerivAt_const _ _⟩⟩

theorem time : TimeC1 (fun t (_ : X) => t) :=
  ⟨fun _ _ => 1, Eventually.of_forall fun _ _ =>
    ⟨continuousAt_fst, continuousAt_const, hasDerivAt_id' _⟩⟩

theorem slices {f : ℝ → X → V} (h : TimeC1 f) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Continuous (f t) := by
  obtain ⟨d, hd⟩ := h
  filter_upwards [hd] with t ht
  exact continuous_iff_continuousAt.mpr fun x =>
    (ht x).1.comp (continuousAt_const.prodMk continuousAt_id)

theorem derivative_zero {f : ℝ → X → V} (h : TimeC1 f) {g : X → V}
    (hg : ∀ x, HasDerivAt (fun t => f t x) (g x) 0) : Continuous g := by
  obtain ⟨d, hd⟩ := h
  have h₀ := hd.self_of_nhds
  rw [show g = d 0 from funext fun x => (hg x).unique (h₀ x).2.2]
  exact continuous_iff_continuousAt.mpr fun x =>
    (h₀ x).2.1.comp (continuousAt_const.prodMk continuousAt_id)

theorem mul {f g : ℝ → X → ℝ} (hf : TimeC1 f) (hg : TimeC1 g) :
    TimeC1 (fun t x => f t x * g t x) := by
  obtain ⟨df, hf⟩ := hf
  obtain ⟨dg, hg⟩ := hg
  refine ⟨fun t x => df t x * g t x + f t x * dg t x, ?_⟩
  filter_upwards [hf, hg] with t ht hu x
  obtain ⟨a,b,c⟩ := ht x
  obtain ⟨u,v,w⟩ := hu x
  exact ⟨a.mul u, (b.mul u).add (a.mul v), c.fun_mul w⟩

theorem add {f g : ℝ → X → ℝ} (hf : TimeC1 f) (hg : TimeC1 g) :
    TimeC1 (fun t x => f t x + g t x) := by
  obtain ⟨df, hf⟩ := hf
  obtain ⟨dg, hg⟩ := hg
  refine ⟨fun t x => df t x + dg t x, ?_⟩
  filter_upwards [hf, hg] with t ht hu x
  obtain ⟨a,b,c⟩ := ht x
  obtain ⟨u,v,w⟩ := hu x
  exact ⟨a.add u, b.add v, c.add w⟩

theorem product {ι : Type*} (s : Finset ι) {f : ι → ℝ → X → ℝ}
    (hf : ∀ i, TimeC1 (f i)) : TimeC1 (fun t x => ∏ i ∈ s, f i t x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact constant continuous_const
  | @insert i s hi ih => simp only [Finset.prod_insert hi]; exact (hf i).mul ih

theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → X → ℝ}
    (hf : ∀ i, TimeC1 (f i)) : TimeC1 (fun t x => ∑ i ∈ s, f i t x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact constant continuous_const
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (hf i).add ih

theorem prodMk {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℝ → X → V} {g : ℝ → X → W} (hf : TimeC1 f) (hg : TimeC1 g) :
    TimeC1 (fun t x => (f t x, g t x)) := by
  obtain ⟨df, hf⟩ := hf
  obtain ⟨dg, hg⟩ := hg
  refine ⟨fun t x => (df t x, dg t x), ?_⟩
  filter_upwards [hf, hg] with t ht hu x
  exact ⟨(ht x).1.prodMk (hu x).1, (ht x).2.1.prodMk (hu x).2.1,
    (ht x).2.2.prodMk (hu x).2.2⟩

/-- Ordinary C¹ maps can be composed with any such family. -/
theorem comp {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℝ → X → V} (hf : TimeC1 f) {g : V → W} (hg : ContDiff ℝ 1 g) :
    TimeC1 (fun t x => g (f t x)) := by
  obtain ⟨df, hf⟩ := hf
  refine ⟨fun t x => fderiv ℝ g (f t x) (df t x), ?_⟩
  filter_upwards [hf] with t ht x
  obtain ⟨a,b,c⟩ := ht x
  exact ⟨hg.continuous.continuousAt.comp a,
    (hg.continuous_fderiv (by norm_num) |>.continuousAt.comp a).clm_apply b,
    (hg.differentiable (by norm_num) (f t x)).hasFDerivAt.comp_hasDerivAt t c⟩

theorem controlled [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasureOnCompacts ν] {f : ℝ → X → ℝ}
    (hf : TimeC1 f) : Controlled ν f := by
  have hcont := hf.slices
  obtain ⟨d, hd⟩ := hf
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hd
  have hdc : ContinuousOn (fun p : ℝ × X => d p.1 p.2)
      (Metric.closedBall (0 : ℝ) r ×ˢ Set.univ) := by
    rintro ⟨t,x⟩ ⟨ht,_⟩
    exact (hs ht x).2.1.continuousWithinAt
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℝ) r).prod isCompact_univ).exists_bound_of_continuousOn hdc
  refine ⟨hcont.mono fun _ h => h.aestronglyMeasurable,
    hcont.self_of_nhds.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    Metric.closedBall (0 : ℝ) r, Metric.closedBall_mem_nhds _ hr,
    fun _ => C, integrable_const _, Eventually.of_forall fun x => ?_⟩
  refine (convex_closedBall (0 : ℝ) r).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (f' := fun t => d t x) (fun t ht => (hs ht x).2.2.hasDerivWithinAt) ?_
  intro t ht
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_nnabs]
  exact (hC (t,x) ⟨ht, Set.mem_univ x⟩).trans (le_abs_self _)

end TimeC1


/-- C¹ regularity in time can be checked locally near each point of the
initial fiber. No uniform choice of time interval is required here. -/
theorem TimeC1.of_germs [CompactSpace X] {f : ℝ → X → V}
    (h : ∀ x : X, ∀ᶠ p : ℝ × X in 𝓝 (0,x),
      ContinuousAt (fun q : ℝ × X => f q.1 q.2) p ∧
      ContinuousAt (fun q : ℝ × X => deriv (fun t => f t q.2) q.1) p ∧
      DifferentiableAt ℝ (fun t => f t p.2) p.1) : TimeC1 f := by
  let D := {p : ℝ × X | ContinuousAt (fun q : ℝ × X => f q.1 q.2) p ∧
      ContinuousAt (fun q : ℝ × X => deriv (fun t => f t q.2) q.1) p ∧
      DifferentiableAt ℝ (fun t => f t p.2) p.1}
  have hh : ({0} : Set ℝ) ×ˢ (Set.univ : Set X) ⊆ interior D := by
    rintro ⟨t,x⟩ ⟨ht,_⟩
    change t = 0 at ht
    subst t
    exact mem_interior_iff_mem_nhds.mpr (h x)
  obtain ⟨u,v,hu,_,h₀,hv,hsub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ isOpen_interior hh
  refine ⟨fun t x => deriv (fun r => f r x) t, ?_⟩
  filter_upwards [hu.mem_nhds (h₀ (Set.mem_singleton _))] with t ht x
  have hp : (t,x) ∈ D := interior_subset (hsub ⟨ht, hv (Set.mem_univ x)⟩)
  exact ⟨hp.1, hp.2.1, hp.2.2.hasDerivAt⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {k : ℕ}

theorem TimeC1.symplectic {f g : ℝ → X → E} (hf : TimeC1 f) (hg : TimeC1 g) :
    TimeC1 (fun t x => symp (f t x) (g t x)) := by
  obtain ⟨df, hf⟩ := hf
  obtain ⟨dg, hg⟩ := hg
  refine ⟨fun t x => (inner ℂ (f t x) (dg t x) + inner ℂ (df t x) (g t x)).im, ?_⟩
  filter_upwards [hf, hg] with t ht hu x
  obtain ⟨a,b,c⟩ := ht x
  obtain ⟨u,v,w⟩ := hu x
  exact ⟨Complex.continuous_im.continuousAt.comp (a.inner u),
    Complex.continuous_im.continuousAt.comp ((a.inner v).add (b.inner u)),
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (c.inner ℂ w)⟩

/-- A time-dependent Hamiltonian on ambient coordinates, evaluated
along moving paths. Its differential is continuous jointly along the
paths, as supplied by a jointly smooth chart representative. -/
theorem TimeC1.apply_family {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℝ → X → V} (hf : TimeC1 f) (H : X → V → W)
    (hH : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x : X,
      ContinuousAt (fun p : ℝ × X => H p.2 (f p.1 p.2)) (t,x) ∧
      ContinuousAt (fun p : ℝ × X => fderiv ℝ (H p.2) (f p.1 p.2)) (t,x) ∧
      DifferentiableAt ℝ (H x) (f t x)) :
    TimeC1 (fun t x => H x (f t x)) := by
  obtain ⟨df, hf⟩ := hf
  refine ⟨fun t x => fderiv ℝ (H x) (f t x) (df t x), ?_⟩
  filter_upwards [hf, hH] with t ht hu x
  exact ⟨(hu x).1, (hu x).2.1.clm_apply (ht x).2.1,
    (hu x).2.2.hasFDerivAt.comp_hasDerivAt t (ht x).2.2⟩

/-- The finite alternating expansion of the moving symplectic volume
inherits time regularity from the entries of the matrix of the form. -/
theorem NormalJet.volume_regular {P : X → NormalJet E k}
    (h : ∀ i j, TimeC1 (fun t x => symp ((P x).moving i t) ((P x).moving j t))) :
    TimeC1 (fun t x => (P x).volume t) := by
  unfold NormalJet.volume
  refine TimeC1.sum _ (fun π => TimeC1.mul (TimeC1.constant continuous_const) ?_)
  exact TimeC1.product _ (fun _ => h _ _)

theorem NormalJet.density_regular {P : X → NormalJet E k}
    (h : ∀ i j, TimeC1 (fun t x => symp ((P x).moving i t) ((P x).moving j t)))
    (hne : ∀ x, (P x).volume 0 ≠ 0) :
    TimeC1 (fun t x => (P x).density t) := by
  have hv := NormalJet.volume_regular h
  simp only [NormalJet.density, div_eq_mul_inv]
  exact hv.mul (TimeC1.constant (hv.slices.self_of_nhds.inv₀ hne))

variable {A K : X → E} {m : X → ℝ} {c : X → Components E}

/-- The two factors are the pulled-back potential and the relative
volume density. The last condition evaluates the Hamiltonian at the
initial point, keeping the immersion fixed. -/
structure NormalVariation.Regular (P : NormalVariation k A K m) : Prop where
  moving : TimeC1 (fun t x => P.potential x (t, P.path x t))
  volume : TimeC1 (fun t x => (P.jet x).density t)
  fixed : TimeC1 (fun t x => P.potential x (t, P.path x 0))

namespace NormalVariation

/-- Sufficient conditions in continuous moving frames. -/
theorem regular_of_charts (P : NormalVariation k A K m)
    (hpath : TimeC1 (fun t x => P.path x t))
    (hjet : ∀ i, TimeC1 (fun t x => (P.jet x).moving i t))
    (hH : ∀ y : ℝ → X → E, TimeC1 y → (∀ x, y 0 x = P.path x 0) →
      ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x : X,
      ContinuousAt (fun p : ℝ × X => P.potential p.2 (p.1, y p.1 p.2)) (t,x) ∧
      ContinuousAt (fun p : ℝ × X => fderiv ℝ (P.potential p.2) (p.1, y p.1 p.2)) (t,x) ∧
      DifferentiableAt ℝ (P.potential x) (t, y t x)) : P.Regular := by
  have hf := TimeC1.constant hpath.slices.self_of_nhds
  exact ⟨(TimeC1.time.prodMk hpath).apply_family P.potential (hH _ hpath (fun _ => rfl)),
    NormalJet.density_regular (fun i j => (hjet i).symplectic (hjet j)) P.regular,
    (TimeC1.time.prodMk hf).apply_family P.potential (hH _ hf (fun _ => rfl))⟩

variable {P : NormalVariation k A K m}

theorem Regular.integrand (h : P.Regular) : TimeC1 P.integrand :=
  h.moving.mul h.volume

theorem Regular.horizontal (h : P.Regular) : Continuous m := by
  apply h.fixed.derivative_zero
  intro x
  have a := (P.differentiable x).comp_hasDerivAt 0
    ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (P.path x 0)))
  rw [P.horizontal] at a
  exact a

theorem Regular.mixed (h : P.Regular) : Continuous (fun x => symp (A x) (K x)) := by
  have h₁ := h.integrand.derivative_zero P.pointwise
  simpa only [Pi.sub_def, add_sub_cancel_right] using h₁.sub h.horizontal

end NormalVariation

end NonlinearBKNMorphism.Transgression
