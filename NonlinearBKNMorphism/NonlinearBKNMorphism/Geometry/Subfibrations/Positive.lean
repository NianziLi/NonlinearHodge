module

public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-!
# Positivity of the perturbed pullback

For the compactness argument of Li–Sheng, §5, lemma `lem:Sigma_kahler_explicit`,
we work directly on a finite-dimensional vector bundle. Local trivializations
and the compact model sphere suffice, so no global frame or auxiliary bundle
metric is required.
-/

@[expose] public section

open Filter Set Topology Bundle FiberBundle
noncomputable section
namespace NonlinearBKNMorphism.Subfibrations

private theorem uniformOnCompact {U V : Type*} [TopologicalSpace V] {L : Filter U}
    {K : Set V} (hK : IsCompact K) (P : U → V → Prop)
    (h : ∀ v ∈ K, ∀ᶠ z in L ×ˢ 𝓝 v, P z.1 z.2) :
    ∀ᶠ u in L, ∀ v ∈ K, P u v := by
  have hm : ∀ᶠ z in L ×ˢ 𝓝ˢ K, P z.1 z.2 :=
    hK.mem_prod_nhdsSet_of_forall h
  exact hm.curry.mono fun _ hv => hv.self_of_nhdsSet

private theorem threshold (a b : ℝ) (hb : 0 ≤ b) (ha : b = 0 → 0 < a) :
    ∃ r : ℝ, 0 < a + r * b := by
  rcases hb.eq_or_lt with he | hp
  · exact ⟨0, by simpa using ha he.symm⟩
  · exact ⟨(1 - a) / b, by rw [div_mul_cancel₀ _ hp.ne']; linarith⟩

section Bundle
variable {B F : Type*} [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
    [FiberBundle F E] [VectorBundle ℝ F E]

/-- Adding a sufficiently large multiple of a nonnegative homogeneous
quadratic function makes a second quadratic function positive if the
latter is positive on nonzero vectors in the zero locus of the former. -/
theorem positiveOnBundle [CompactSpace B] (a b : TotalSpace F E → ℝ)
    (ac : Continuous a) (bc : Continuous b)
    (ah : ∀ (x : B) (v : E x) (t : ℝ), a ⟨x, t • v⟩ = t ^ 2 * a ⟨x, v⟩)
    (bh : ∀ (x : B) (v : E x) (t : ℝ), b ⟨x, t • v⟩ = t ^ 2 * b ⟨x, v⟩)
    (bn : ∀ z, 0 ≤ b z)
    (ap : ∀ z : TotalSpace F E, z.2 ≠ 0 → b z = 0 → 0 < a z) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ≥ r, ∀ z : TotalSpace F E, z.2 ≠ 0 → 0 < a z + t * b z := by
  let P (t : ℝ) (x : B) := ∀ v : E x, v ≠ 0 → 0 < a ⟨x,v⟩ + t * b ⟨x,v⟩
  suffices h : ∀ᶠ t in atTop, ∀ x ∈ (univ : Set B), P t x by
    obtain ⟨r,hr⟩ := eventually_atTop.1 (h.and (eventually_gt_atTop 0))
    exact ⟨r, (hr r le_rfl).2, fun t ht z => (hr t ht).1 z.1 (mem_univ _) z.2⟩
  apply uniformOnCompact isCompact_univ
  intro x _
  let e := trivializationAt F E x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt F E x
  let inv := e.toOpenPartialHomeomorph.symm
  let L : Filter (ℝ × B) := atTop ×ˢ 𝓝 x
  have hs : ∀ᶠ w in L, ∀ v ∈ Metric.sphere (0 : F) 1,
      0 < a (inv (w.2,v)) + w.1 * b (inv (w.2,v)) := by
    apply uniformOnCompact (isCompact_sphere _ _)
    intro v hv
    have hv0 : v ≠ 0 := by
      rintro rfl
      simp at hv
    have hn : (inv (x,v)).2 ≠ 0 := by
      dsimp only [inv]
      rw [e.symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℝ) _ hx v]
      exact (map_ne_zero_iff _ (e.continuousLinearEquivAt ℝ x hx).symm.injective).2 hv0
    obtain ⟨r, hr⟩ := threshold _ _ (bn (inv (x,v))) (ap _ hn)
    have hc : ContinuousAt inv (x,v) :=
      e.toOpenPartialHomeomorph.continuousAt_symm (e.mem_target.mpr hx)
    have ht : Tendsto (fun z : (ℝ × B) × F => inv (z.1.2, z.2))
        (L ×ˢ 𝓝 v) (𝓝 (inv (x,v))) :=
      hc.tendsto.comp ((tendsto_snd.comp tendsto_fst).prodMk_nhds tendsto_snd)
    have hdr := (ac.continuousAt.tendsto.comp ht).add
      ((bc.continuousAt.tendsto.comp ht).const_mul r)
    have htime : ∀ᶠ z : (ℝ × B) × F in L ×ˢ 𝓝 v, r ≤ z.1.1 :=
      (tendsto_fst.comp tendsto_fst).eventually (eventually_ge_atTop r)
    filter_upwards [hdr.eventually (lt_mem_nhds hr), htime] with z hz ht'
    exact lt_of_lt_of_le hz (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht' (bn _)))
  filter_upwards [hs, tendsto_snd.eventually (e.open_baseSet.mem_nhds hx)] with w hw hbase
  intro v hv
  let A := e.continuousLinearEquivAt ℝ w.2 hbase
  have hd : 0 < ‖A v‖ := norm_pos_iff.mpr ((map_ne_zero_iff A A.injective).2 hv)
  have hn : ‖A v‖⁻¹ • A v ∈ Metric.sphere (0 : F) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le),
      inv_mul_cancel₀ hd.ne']
  have h := hw _ hn
  have he : inv (w.2, ‖A v‖⁻¹ • A v) = ⟨w.2, ‖A v‖⁻¹ • v⟩ := by
    dsimp only [inv]
    rw [e.symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℝ) _ hbase]
    change TotalSpace.mk w.2 (A.symm (‖A v‖⁻¹ • A v)) = _
    rw [map_smul, A.symm_apply_apply]
  rw [he, ah, bh, mul_left_comm w.1, ← mul_add] at h
  exact pos_of_mul_pos_right h (sq_nonneg _)

end Bundle

section Forms

/-! A two-form is evaluated on the actual tangent spaces. Smoothness and
closedness are tested on *all* smooth parametrizations of open Euclidean
sets of arbitrary dimension. This includes inverse coordinate maps, and
lets us use Mathlib's exterior derivative directly. -/

open scoped Manifold ContDiff

variable {A B C : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    {M X S : Type*} [TopologicalSpace M] [ChartedSpace A M]
    [TopologicalSpace X] [ChartedSpace B X]
    [TopologicalSpace S] [ChartedSpace C S]

abbrev TwoForm (A M : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [TopologicalSpace M] [ChartedSpace A M] :=
  (x : M) → TangentSpace 𝓘(ℝ, A) x [⋀^Fin 2]→L[ℝ] ℝ

/-- Real pointwise almost complex structures. -/
structure AlmostComplex (A M : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [TopologicalSpace M] [ChartedSpace A M] where
  J : (x : M) → TangentSpace 𝓘(ℝ, A) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, A) x
  sq : ∀ x v, J x (J x v) = -v

def PseudoHolomorphic (I : AlmostComplex A M) (J : AlmostComplex B X) (u : M → X) :=
  ∀ x v, mfderiv 𝓘(ℝ, A) 𝓘(ℝ, B) u x (I.J x v) =
    J.J (u x) (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, B) u x v)

def TypeEleven (I : AlmostComplex A M) (Ω : TwoForm A M) :=
  ∀ x v w, Ω x ![I.J x v,I.J x w] = Ω x ![v,w]

def diagonal (I : AlmostComplex A M) (Ω : TwoForm A M)
    (z : TangentBundle 𝓘(ℝ, A) M) : ℝ :=
  Ω z.1 ![z.2, I.J z.1 z.2]

def pullTwo (A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    {M : Type*} [TopologicalSpace M] [ChartedSpace A M]
    (u : M → X) (Ω : TwoForm B X) : TwoForm A M :=
  fun x => (Ω (u x)).compContinuousLinearMap (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, B) u x)

/-- Coefficients on a Euclidean parameter domain. -/
def onPlot (Ω : TwoForm A M) {n : ℕ} (p : (Fin n → ℝ) → M) (x : Fin n → ℝ) :
    (Fin n → ℝ) [⋀^Fin 2]→L[ℝ] ℝ :=
  (pullTwo (Fin n → ℝ) p Ω x).compContinuousLinearMap (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm

def SmoothTwo (Ω : TwoForm A M) :=
  ∀ {n : ℕ} (p : (Fin n → ℝ) → M) (U : Set (Fin n → ℝ)), IsOpen U →
    ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, A) ∞ p U →
    ContDiffOn ℝ ∞ (onPlot Ω p) U

def ClosedTwo (Ω : TwoForm A M) :=
  ∀ {n : ℕ} (p : (Fin n → ℝ) → M) (U : Set (Fin n → ℝ)), IsOpen U →
    ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, A) ∞ p U →
    ∀ x ∈ U, extDeriv (onPlot Ω p) x = 0

def Hermitian (I : AlmostComplex A M) (Ω : TwoForm A M) :=
  SmoothTwo Ω ∧ TypeEleven I Ω ∧ ∀ z : TangentBundle 𝓘(ℝ, A) M,
    z.2 ≠ 0 → 0 < diagonal I Ω z

theorem onPlot_pullTwo {u : M → X} (hu : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, B) ∞ u)
    (Ω : TwoForm B X) {n : ℕ} {p : (Fin n → ℝ) → M} {U : Set (Fin n → ℝ)}
    (ho : IsOpen U) (hp : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, A) ∞ p U) :
    EqOn (onPlot (pullTwo A u Ω) p) (onPlot Ω (u ∘ p)) U := by
  intro x hx
  unfold onPlot pullTwo
  rw [mfderiv_comp x ((hu (p x)).mdifferentiableAt (by simp))
    ((hp.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp))]
  rfl

theorem SmoothTwo.pull {u : M → X} (hu : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, B) ∞ u)
    {Ω : TwoForm B X} (h : SmoothTwo Ω) : SmoothTwo (pullTwo A u Ω) := by
  intro n p U ho hp
  exact (h (u ∘ p) U ho (hu.comp_contMDiffOn hp)).congr (onPlot_pullTwo hu Ω ho hp)

theorem ClosedTwo.pull {u : M → X} (hu : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, B) ∞ u)
    {Ω : TwoForm B X} (h : ClosedTwo Ω) : ClosedTwo (pullTwo A u Ω) := by
  intro n p U ho hp x hx
  have he : onPlot (pullTwo A u Ω) p =ᶠ[𝓝 x] onPlot Ω (u ∘ p) :=
    Filter.mem_of_superset (ho.mem_nhds hx) fun _ hy => onPlot_pullTwo hu Ω ho hp hy
  rw [extDeriv, he.fderiv_eq]
  exact h _ _ ho (hu.comp_contMDiffOn hp) _ hx

theorem SmoothTwo.addScaled {Ω η : TwoForm A M} (h : SmoothTwo Ω)
    (k : SmoothTwo η) (t : ℝ) : SmoothTwo (Ω + t • η) := by
  intro n p U ho hp
  exact (h p U ho hp).add ((k p U ho hp).const_smul t)

theorem ClosedTwo.addScaled {Ω η : TwoForm A M} (h : ClosedTwo Ω) (k : ClosedTwo η)
    (hΩ : SmoothTwo Ω) (hη : SmoothTwo η) (t : ℝ) : ClosedTwo (Ω + t • η) := by
  intro n p U ho hp x hx
  have hd := ((hΩ p U ho hp).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  have he := ((hη p U ho hp).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  change extDeriv (onPlot Ω p + t • onPlot η p) x = 0
  rw [extDeriv_add hd (he.const_smul t), extDeriv_smul, h p U ho hp x hx, k p U ho hp x hx,
    smul_zero, add_zero]

theorem pullTwo_apply (Ω : TwoForm B X) (u : M → X) (x : M)
    (v w : TangentSpace 𝓘(ℝ,A) x) : pullTwo A u Ω x ![v,w] =
      Ω (u x) ![mfderiv 𝓘(ℝ,A) 𝓘(ℝ,B) u x v, mfderiv 𝓘(ℝ,A) 𝓘(ℝ,B) u x w] := by
  rw [pullTwo, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext j
  fin_cases j <;> rfl

theorem TypeEleven.pull {I : AlmostComplex A M} {J : AlmostComplex B X}
    {u : M → X} (hu : PseudoHolomorphic I J u) {Ω : TwoForm B X} (h : TypeEleven J Ω) :
    TypeEleven I (pullTwo A u Ω) := by
  intro x v w
  rw [pullTwo_apply, pullTwo_apply, hu, hu, h]

theorem TypeEleven.addScaled {I : AlmostComplex A M} {Ω η : TwoForm A M}
    (h : TypeEleven I Ω) (k : TypeEleven I η) (t : ℝ) : TypeEleven I (Ω + t • η) := by
  intro x v w
  change Ω x _ + t • η x _ = Ω x _ + t • η x _
  rw [h, k]

theorem diagonal_smul (I : AlmostComplex A M) (Ω : TwoForm A M)
    (x : M) (v : TangentSpace 𝓘(ℝ,A) x) (t : ℝ) :
    diagonal I Ω ⟨x, t • v⟩ = t ^ 2 * diagonal I Ω ⟨x,v⟩ := by
  change Ω x ![t • v, I.J x (t • v)] = t ^ 2 * Ω x ![v,I.J x v]
  rw [map_smul]
  have hv : ![t • v, t • I.J x v] = fun i : Fin 2 => t • ![v, I.J x v] i := by
    funext j
    fin_cases j <;> rfl
  rw [hv]
  simpa using (Ω x).toContinuousMultilinearMap.map_smul_univ
    (fun _ => t) ![v, I.J x v]

theorem diagonal_pull {I : AlmostComplex A M} {J : AlmostComplex B X}
    {u : M → X} (hu : PseudoHolomorphic I J u) (Ω : TwoForm B X) :
    diagonal I (pullTwo A u Ω) = diagonal J Ω ∘ tangentMap 𝓘(ℝ,A) 𝓘(ℝ,B) u := by
  funext z
  unfold diagonal
  rw [pullTwo_apply, hu]
  rfl

/-- An immersion on the fibers is an immersion of the total spaces, by
the chain rule. This only uses injectivity on the vertical kernel. -/
theorem immersion_of_vertical {u : M → X} {f : X → S}
    (hu : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ u) (hf : ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,C) ∞ f)
    (hi : ∀ x v, mfderiv 𝓘(ℝ,A) 𝓘(ℝ,C) (f ∘ u) x v = 0 →
        mfderiv 𝓘(ℝ,A) 𝓘(ℝ,B) u x v = 0 → v = 0) (x : M) :
    Function.Injective (mfderiv 𝓘(ℝ,A) 𝓘(ℝ,B) u x) := by
  intro v w hvw
  have hv : mfderiv 𝓘(ℝ,A) 𝓘(ℝ,B) u x (v - w) = 0 := by rw [map_sub, hvw, sub_self]
  apply sub_eq_zero.mp
  apply hi x _ _ hv
  rw [mfderiv_comp x ((hf (u x)).mdifferentiableAt (by simp))
      ((hu x).mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply, hv, map_zero]

variable [IsManifold 𝓘(ℝ,A) 1 M] [IsManifold 𝓘(ℝ,B) 1 X]
    [IsManifold 𝓘(ℝ,C) 1 S]

/-- Lemma `lem:Sigma_kahler_explicit` in real tangent notation.
The base and fiber forms use the sign convention Ω(v,Jv) > 0.
The two continuity hypotheses are the regularity of these diagonal
evaluations on the tangent bundles. The result works for almost complex
structures and does not need integrability or surjectivity. -/
theorem hermitianAdiabatic [CompactSpace M] [FiniteDimensional ℝ A]
    {u : M → X} {f : X → S}
    (hu : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ u) (hf : ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,C) ∞ f)
    (hi : ∀ x v, mfderiv 𝓘(ℝ,A) 𝓘(ℝ,C) (f ∘ u) x v = 0 →
        mfderiv 𝓘(ℝ,A) 𝓘(ℝ,B) u x v = 0 → v = 0)
    {I : AlmostComplex A M} {J : AlmostComplex B X} {K : AlmostComplex C S}
    (hju : PseudoHolomorphic I J u) (hjp : PseudoHolomorphic I K (f ∘ u))
    {Ω : TwoForm B X} {η : TwoForm C S}
    (hΩ : SmoothTwo Ω) (ht : TypeEleven J Ω)
    (hv : ∀ z : TangentBundle 𝓘(ℝ,B) X,
      mfderiv 𝓘(ℝ,B) 𝓘(ℝ,C) f z.1 z.2 = 0 → z.2 ≠ 0 → 0 < diagonal J Ω z)
    (hη : Hermitian K η) (co : Continuous (diagonal J Ω)) (ce : Continuous (diagonal K η)) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ≥ r,
      Hermitian I (pullTwo A u Ω + t • pullTwo A (f ∘ u) η) ∧
      (ClosedTwo η → ClosedTwo Ω → ClosedTwo (pullTwo A u Ω + t • pullTwo A (f ∘ u) η)) := by
  have hp := hf.comp hu
  have ca : Continuous (diagonal I (pullTwo A u Ω)) := by
    rw [diagonal_pull hju]
    exact co.comp (hu.continuous_tangentMap (by simp))
  have cb : Continuous (diagonal I (pullTwo A (f ∘ u) η)) := by
    rw [diagonal_pull hjp]
    exact ce.comp (hp.continuous_tangentMap (by simp))
  have pos : ∀ z : TangentBundle 𝓘(ℝ,A) M,
      mfderiv 𝓘(ℝ,A) 𝓘(ℝ,C) (f ∘ u) z.1 z.2 ≠ 0 →
      0 < diagonal I (pullTwo A (f ∘ u) η) z := by
    intro z hz
    rw [diagonal_pull hjp]
    exact hη.2.2 _ hz
  have bn : ∀ z, 0 ≤ diagonal I (pullTwo A (f ∘ u) η) z := by
    intro z
    by_cases h : mfderiv 𝓘(ℝ,A) 𝓘(ℝ,C) (f ∘ u) z.1 z.2 = 0
    · rw [diagonal_pull hjp]
      change 0 ≤ diagonal K η ⟨(f ∘ u) z.1, mfderiv 𝓘(ℝ,A) 𝓘(ℝ,C) (f ∘ u) z.1 z.2⟩
      rw [h]
      have he := diagonal_smul K η ((f ∘ u) z.1) 0 0
      simp only [zero_smul, zero_pow (by decide : 2 ≠ 0), zero_mul] at he
      exact he.ge
    · exact (pos z h).le
  have ap : ∀ z : TangentBundle 𝓘(ℝ,A) M, z.2 ≠ 0 →
      diagonal I (pullTwo A (f ∘ u) η) z = 0 → 0 < diagonal I (pullTwo A u Ω) z := by
    intro z hz hb
    have hd : mfderiv 𝓘(ℝ,A) 𝓘(ℝ,C) (f ∘ u) z.1 z.2 = 0 :=
      Classical.byContradiction fun he => (pos z he).ne' hb
    rw [diagonal_pull hju]
    apply hv
    · rw [mfderiv_comp z.1 ((hf (u z.1)).mdifferentiableAt (by simp))
          ((hu z.1).mdifferentiableAt (by simp))] at hd
      exact hd
    · exact fun he => hz (hi _ _ hd he)
  obtain ⟨r, hr, h⟩ := positiveOnBundle _ _ ca cb (diagonal_smul I _) (diagonal_smul I _) bn ap
  refine ⟨r, hr, fun t ht' => ?_⟩
  have a : SmoothTwo (pullTwo A u Ω) := SmoothTwo.pull hu hΩ
  have b : SmoothTwo (pullTwo A (f ∘ u) η) := SmoothTwo.pull hp hη.1
  exact ⟨⟨a.addScaled b t, (ht.pull hju).addScaled (hη.2.1.pull hjp) t, h t ht'⟩,
    fun h1 h2 => ClosedTwo.addScaled (ClosedTwo.pull hu h2) (ClosedTwo.pull hp h1) a b t⟩

end Forms

end NonlinearBKNMorphism.Subfibrations
