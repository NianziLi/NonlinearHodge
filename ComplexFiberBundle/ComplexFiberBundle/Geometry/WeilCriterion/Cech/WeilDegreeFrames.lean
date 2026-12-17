import ComplexFiberBundle.Geometry.WeilCriterion.Endomorphisms.WeilIndecomposable

/-! # Invariance of the determinant degree under holomorphic changes of frame -/

noncomputable section

open TopologicalSpace Topology
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.Weil.Remak

local notation "IC" => 𝓘(ℂ, ℂ)

variable {S ι V : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [Fintype ι]
  {O : ι → Opens S} {J : ι → ι → S → ℂ →L[ℂ] ℂ}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {A B : Bundle O V} (F : CurveCover O J) (L : Hom A B)

include F in
/-- Choose a holomorphic logarithm of the frame determinant on each patch.
The argument also works for empty patches. -/
theorem Hom.exists_frameLogs
    (nz : ∀ i s, s ∈ O i → LinearMap.det (L.matrix i s).toLinearMap ≠ 0) :
    ∃ f : ι → S → ℂ, (∀ i, MDifferentiableOn IC IC (f i) (O i)) ∧
      ∀ i s, s ∈ O i → Complex.exp (f i s) = LinearMap.det (L.matrix i s).toLinearMap := by
  classical
  letI : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
  let g (i : ι) (s : S) := if h : s ∈ O i then Units.mk0 _ (nz i s h) else 1
  have eq (i : ι) (s : S) (hs : s ∈ O i) :
      (g i s : ℂ) = LinearMap.det (L.matrix i s).toLinearMap := by
    rw [show g i s = _ from dif_pos hs]
    rfl
  have hol (i : ι) :
      MDifferentiableOn IC IC (fun s => LinearMap.det (L.matrix i s).toLinearMap) (O i) := by
    intro s hs
    exact ((differentiable_end_det (L.matrix i s)).comp_mdifferentiableAt
      ((L.hol i).mdifferentiableAt ((O i).isOpen.mem_nhds hs))).mdifferentiableWithinAt
  have cont (i : ι) : ContinuousOn (g i) (O i) :=
    Units.isEmbedding_val₀.isInducing.continuousOn_iff.mpr ((hol i).continuousOn.congr (eq i))
  have sc (i : ι) : (O i : Set S).Nonempty → SimplyConnectedSpace ↥(O i : Set S) := by
    rw [← Set.inter_self (O i : Set S)]
    exact F.doubles i i
  choose t ht hp using fun i =>
    LiftedTransitions.exists_on_overlap complexExponentialCover_covering
      complexExponentialCover_surjective (O i).isOpen (sc i) (cont i)
  let f (i : ι) (s : S) := Multiplicative.toAdd (t i s)
  have exp (i : ι) (s : S) (hs : s ∈ O i) :
      Complex.exp (f i s) = LinearMap.det (L.matrix i s).toLinearMap :=
    (congrArg (fun u : ℂˣ => (u : ℂ)) (hp i s hs)).trans (eq i s hs)
  exact ⟨f, fun i => LiftedTransitions.holomorphic_log_of_exp
    (O i).isOpen (hol i) (ht i) (exp i), exp⟩

/-- The cocycle of the target determinant differs from that of the source
by the ratios of the frame determinants. -/
theorem Hom.degree_eq_of_det_ne_zero
    (nz : ∀ i s, s ∈ O i → LinearMap.det (L.matrix i s).toLinearMap ≠ 0) :
    A.degree F = B.degree F := by
  obtain ⟨f,hf,he⟩ := L.exists_frameLogs F nz
  symm
  apply (B.detLogs F).degree_changeFrame (A.detLogs F) F.trace F.pair f
    (fun i => (hf i).continuousOn)
  intro i j s hi hj
  have h : (L.matrix j s).toLinearMap.comp (A.T i j s).toLinearMap =
      (B.T i j s).toLinearMap.comp (L.matrix i s).toLinearMap :=
    LinearMap.ext (L.comm i j s hi hj)
  unfold Bundle.detLogs
  rw [Complex.exp_sub, he j s hj, he i s hi,
    (A.exists_detLogs F.doubles).choose_spec i j s hi hj,
    (B.exists_detLogs F.doubles).choose_spec i j s hi hj,
    div_mul_eq_mul_div, div_eq_iff (nz i s hi), ← LinearMap.det_comp,
    h, LinearMap.det_comp]

/-- For equal finite-dimensional fibers, pointwise injectivity suffices. -/
theorem Hom.degree_eq_of_injective
    (inj : ∀ i s, s ∈ O i → Function.Injective (L.matrix i s)) :
    A.degree F = B.degree F := by
  apply L.degree_eq_of_det_ne_zero F
  intro i s hs hz
  exact (LinearMap.bot_lt_ker_of_det_eq_zero hz).ne
    (LinearMap.ker_eq_bot.mpr (inj i s hs)).symm

/-- A holomorphic isomorphism preserves the degree on the same cover.
Only the left inverse identity is needed in equal rank. -/
theorem Hom.degree_eq (K : Hom B A)
    (left : ∀ i s, s ∈ O i → ∀ w, K.matrix i s (L.matrix i s w) = w) :
    A.degree F = B.degree F :=
  L.degree_eq_of_injective F (fun i s hs =>
    Function.LeftInverse.injective (g := K.matrix i s) (left i s hs))

end NonlinearHodge.PaperGeometry.Weil.Remak
