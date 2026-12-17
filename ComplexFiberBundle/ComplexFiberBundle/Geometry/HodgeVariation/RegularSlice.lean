import ComplexFiberBundle.Geometry.HodgeVariation.RegularHighGraph
import ComplexFiberBundle.Geometry.HodgeVariation.RegularProduct
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open TwoLevelSlice
variable {E G N H : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup N] [NormedSpace ℂ N] [CompleteSpace N]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]

variable {P M : Type} [NormedAddCommGroup P] [InnerProductSpace ℂ P] [CompleteSpace P]
    [NormedAddCommGroup M] [NormedSpace ℂ M] [CompleteSpace M]
    {D : E →L[ℂ] N} {U : G →L[ℂ] E} {V : H →L[ℂ] E}
    {e : ((G × H) × N) ≃L[ℂ] E}
    {K : P →L[ℂ] M} {j : P →L[ℂ] E} {T : H →L[ℂ] P}


omit [CompleteSpace G] [CompleteSpace P] [CompleteSpace E] [FiniteDimensional ℂ H] in
theorem derive_translate {a : G × P → E}
    (ha : a 0 = 0) (sa : ContDiffAt ℝ 1 a 0)
    (da : ∀ g x, fderiv ℝ a 0 (g,x) = U g + j x)
    {s : H → P} (hs : s 0 = 0) (ss : ContDiffAt ℂ 1 s 0) (ds : HasFDerivAt s T 0)
    (hj : ∀ h, j (T h) = V h) :
    let r := fun x : G × H => a (x.1,s x.2)
    r 0 = 0 ∧ ContDiffAt ℝ 1 r 0 ∧
      HasFDerivAt r ((U.coprod V).restrictScalars ℝ) 0 := by
  let t := fun p : G × H => (p.1,s p.2)
  have hz : t 0 = 0 := by simp [t,hs]
  have ht : ContDiffAt ℝ 1 t 0 :=
    contDiffAt_fst.prodMk ((ss.restrict_scalars ℝ).comp (f := Prod.snd) 0 contDiffAt_snd)
  have h₁ : ContDiffAt ℝ 1 a (t 0) := hz.symm ▸ sa
  have di := hasFDerivAt_fst.prodMk
    ((ds.restrictScalars ℝ).comp (f := Prod.snd (α := G)) 0 hasFDerivAt_snd)
  have d := (h₁.differentiableAt one_ne_zero).hasFDerivAt.comp (f := t) 0 di
  refine ⟨(congrArg a hz).trans ha,h₁.comp (f := t) 0 ht,?_⟩
  convert d using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro v
  change U v.1 + V v.2 = fderiv ℝ a (t 0) (v.1,T v.2)
  rw [hz,da,hj]

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {X : Type*} {q : X} {R : Y → X → Prop} {O : Set Y}
    {d : ℕ} {V : (Fin d → ℂ) →L[ℂ] E} {T : (Fin d → ℂ) →L[ℂ] P}
    {e : ((G × (Fin d → ℂ)) × N) ≃L[ℂ] E}

omit [CompleteSpace E] in
/-- Derive the high regularity slice and a low regularity product
from the linear coordinates of the low equation. Only the values of
the original equations and their differentials at zero enter the
normalization of the coordinates. -/
theorem product_from_kernel (I : E →L[ℂ] Y) (L : Y →L[ℂ] E)
    (hl : Function.LeftInverse L I) (ht : range (I.comp U) = closure O)
    (he : ∀ v, e (v,0) = U v.1 + V v.2)
    (hD : ∀ v w, D (e (v,w)) = w)
    (hs : Function.Surjective K)
    (hT : ∀ h, K (T h) = 0) (hj : ∀ h, j (T h) = V h)
    (hk : ∀ x, K x = 0 → D (j x) = 0)
    (h₀ : ∀ x, K x = 0 → j x ∈ range U → x = 0)
    {F : E → N} (hf : F 0 = 0) (sf : ContDiffAt ℂ 1 F 0) (df : HasFDerivAt F D 0)
    {f : P → M} (hf' : f 0 = 0) (sf' : ContDiffAt ℂ 1 f 0) (df' : HasFDerivAt f K 0)
    {a : G × P → E} (ha : a 0 = 0) (sa : ContDiffAt ℝ 1 a 0)
    (da : ∀ g x, fderiv ℝ a 0 (g,x) = U g + j x)
    (hz : ∀ᶠ x in 𝓝 0, f x.2 = 0 → F (a x) = 0)
    (hr : ∀ᶠ y in 𝓝 0, ∀ x, R y x → I (L y) = y ∧ F (L y) = 0)
    (π : P → X) (hπ : π 0 = q)
    (hq : ∀ᶠ z in 𝓝 0, f z.2 = 0 → ∀ x, R (I (a z)) x → π z.2 = x) :
    ∃ s : (Fin d → ℂ) → P, s 0 = 0 ∧ ContDiffAt ℂ 1 s 0 ∧ HasFDerivAt s T 0 ∧
      (∀ᶠ h in 𝓝 0, f (s h) = 0) ∧ (∀ᶠ z in 𝓝 0, f z = 0 → z ∈ range s) ∧
      ∃ (C : LocalProduct O R q) (b : (Fin C.d → ℂ) ≃L[ℂ] (Fin d → ℂ)),
        ∀ y, C.label y = π (s (b y)) := by
  obtain ⟨b,hb,hK⟩ := high_kernel he hD hs hT hj hk h₀
  obtain ⟨s,hso,ss,ds,hsol,hrange⟩ := high_graph hb hK hf' sf' df'
  let t := fun v : G × (Fin d → ℂ) => (v.1,s v.2)
  have ht' : Tendsto t (𝓝 0) (𝓝 0) := by
    have he : t 0 = 0 := by simp [t,hso]
    have hh : ContinuousAt t 0 := continuousAt_fst.prodMk
      (ss.continuousAt.comp (f := (Prod.snd : G × (Fin d → ℂ) → (Fin d → ℂ))) continuousAt_snd)
    simpa only [ContinuousAt,he] using hh
  have hu : Tendsto (Prod.snd : G × (Fin d → ℂ) → (Fin d → ℂ)) (𝓝 0) (𝓝 0) := continuousAt_snd
  obtain ⟨ho,sr,dr⟩ := derive_translate ha sa da hso ss ds hj
  refine ⟨s,hso,ss,ds,hsol,hrange.mono (fun z hz h => ⟨_,(hz h).symm⟩),?_⟩
  apply product_of_regular_solution I L e hl _ (B := U.coprod V) he hD hf sf df ho sr dr _
    hr (π ∘ s) (by simp [hso,hπ])
  · filter_upwards [ht'.eventually hq,hu.eventually hsol] with v h h'
    exact h h'
  · change range (fun g : G => I (U g + V 0)) = closure O
    simp only [map_zero,add_zero]
    exact ht
  · filter_upwards [ht'.eventually hz,hu.eventually hsol] with v h h'
    exact h h'

/-- Construct the full quotient product starting with unsplit
equations and dense smooth directions in the low kernel. -/
theorem product_from_smooth_kernel (I : E →L[ℂ] Y) (L : Y →L[ℂ] E)
    (hl : Function.LeftInverse L I) (ht : range (I.comp U) = closure O)
    (hds : Function.Surjective D) (hi : Function.Injective U) (hc : IsClosed (range U))
    (hu : ∀ g, D (U g) = 0) (hv : ∀ h, D (V h) = 0)
    (htr : ∀ h, V h ∈ range U → h = 0)
    (S : Set E) (hd : ∀ z, D z = 0 → z ∈ closure S)
    (hsm : ∀ z ∈ S, ∃ g h, U g + V h = z)
    (hs : Function.Surjective K)
    (hT : ∀ h, K (T h) = 0) (hj : ∀ h, j (T h) = V h)
    (hk : ∀ x, K x = 0 → D (j x) = 0)
    (h₀ : ∀ x, K x = 0 → j x ∈ range U → x = 0)
    {F : E → N} (hf : F 0 = 0) (sf : ContDiffAt ℂ 1 F 0) (df : HasFDerivAt F D 0)
    {f : P → M} (hf' : f 0 = 0) (sf' : ContDiffAt ℂ 1 f 0) (df' : HasFDerivAt f K 0)
    {a : G × P → E} (ha : a 0 = 0) (sa : ContDiffAt ℝ 1 a 0)
    (da : ∀ g x, fderiv ℝ a 0 (g,x) = U g + j x)
    (hz : ∀ᶠ x in 𝓝 0, f x.2 = 0 → F (a x) = 0)
    (hr : ∀ᶠ y in 𝓝 0, ∀ x, R y x → I (L y) = y ∧ F (L y) = 0)
    (π : P → X) (hπ : π 0 = q)
    (hq : ∀ᶠ z in 𝓝 0, f z.2 = 0 → ∀ x, R (I (a z)) x → π z.2 = x) :
    ∃ s : (Fin d → ℂ) → P, s 0 = 0 ∧ ContDiffAt ℂ 1 s 0 ∧ HasFDerivAt s T 0 ∧
      (∀ᶠ h in 𝓝 0, f (s h) = 0) ∧ (∀ᶠ z in 𝓝 0, f z = 0 → z ∈ range s) ∧
      ∃ (C : LocalProduct O R q) (b : (Fin C.d → ℂ) ≃L[ℂ] (Fin d → ℂ)),
        ∀ y, C.label y = π (s (b y)) := by
  obtain ⟨b,hb,hD⟩ := split_kernel D U V hds hi hc hu hv htr S hd hsm
  exact product_from_kernel I L hl ht hb hD hs hT hj hk h₀ hf sf df hf' sf' df'
    ha sa da hz hr π hπ hq

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart
end
