import NonlinearBKNMorphism.Geometry.Linearization.FlatSection
import NonlinearBKNMorphism.Geometry.Linearization.HiggsSection

/-!
# Frame changes for the two linearizations

At a common zero the derivative of a pushed-forward field is conjugated by
the change of frame. For a horizontal section the same change of frame
intertwines the two pullback connections. We prove both statements directly
for arbitrary germs. Neither the fiber coordinates nor the transition map
need be linear.
-/

noncomputable section
open Filter
open scoped Topology

namespace NonlinearBKNMorphism.Linearization

section Higgs

variable {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup V'] [NormedSpace ℂ V']

/-- A change of holomorphic fiber chart K converts a local field F into G.
At a zero, their linearizations intertwine. -/
theorem verticalD_naturality {K : V → V'} {F : V → V} {G : V' → V'} {z : V}
    (hK : ContDiffAt ℂ 2 K z) (hF : DifferentiableAt ℂ F z)
    (hG : DifferentiableAt ℂ G (K z)) (hz : F z = 0)
    (push : ∀ᶠ y in 𝓝 z, G (K y) = fderiv ℂ K y (F y)) :
    (fderiv ℂ G (K z)).comp (fderiv ℂ K z) = (fderiv ℂ K z).comp (fderiv ℂ F z) := by
  have eq : G ∘ K =ᶠ[𝓝 z] fun y => fderiv ℂ K y (F y) := push
  have d := (hK.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have e := eq.fderiv_eq (𝕜 := ℂ)
  rw [(hG.hasFDerivAt.comp z (hK.differentiableAt two_ne_zero).hasFDerivAt).fderiv,
    (d.hasFDerivAt.clm_apply hF.hasFDerivAt).fderiv, hz, map_zero, add_zero] at e
  exact e

end Higgs

namespace RealChart

variable {B V V' : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V']
    {Γ : B × V → B →L[ℝ] V} {Δ : B × V' → B →L[ℝ] V'}
    {u W : B → V} {v : B → B} {x : B} {K : B × V → V'}

/-- Section written in the second fiber chart. -/
def rechart (K : B × V → V') (u : B → V) (t : B) := K (t,u t)

/-- Transition on sections of the pulled-back vertical tangent. -/
def changeFrame (K : B × V → V') (u W : B → V) (t : B) :=
  fderiv ℝ K (t,u t) (0,W t)

/-- The ordinary horizontal lift law on a chart overlap. -/
def RelatedAt (K : B × V → V') (Γ : B × V → B →L[ℝ] V)
    (Δ : B × V' → B →L[ℝ] V') (p : B × V) : Prop :=
  ∀ b, Δ (p.1,K p) b = fderiv ℝ K p (b, Γ p b)

theorem flat_rechart (hK : DifferentiableAt ℝ K (x,u x)) (hu : DifferentiableAt ℝ u x)
    (h : fderiv ℝ u x = Γ (x,u x)) (hrel : RelatedAt K Γ Δ (x,u x)) :
    fderiv ℝ (rechart K u) x = Δ (x,rechart K u x) := by
  have d := hK.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk hu.hasFDerivAt)
  apply ContinuousLinearMap.ext
  intro b
  refine (DFunLike.congr_fun d.fderiv b).trans ?_
  rw [h]
  exact (hrel b).symm

private theorem d_changeFrame (hK : ContDiffAt ℝ 2 K (x,u x))
    (hu : DifferentiableAt ℝ u x) (hW : DifferentiableAt ℝ W x) (a : B) :
    fderiv ℝ (changeFrame K u W) x a =
      fderiv ℝ K (x,u x) (0,fderiv ℝ W x a) +
      fderiv ℝ (fderiv ℝ K) (x,u x) (a,fderiv ℝ u x a) (0,W x) := by
  have d := (hK.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have d₁ := d.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk hu.hasFDerivAt)
  have d₂ := (hasFDerivAt_const (𝕜 := ℝ) (0 : B) x).prodMk hW.hasFDerivAt
  exact DFunLike.congr_fun (d₁.clm_apply d₂).fderiv a

private theorem d_lift_change (hK : ContDiffAt ℝ 2 K (x,u x))
    (hrel : ∀ᶠ p in 𝓝 (x,u x), RelatedAt K Γ Δ p)
    (hΓ : DifferentiableAt ℝ (lift Γ v) (x,u x))
    (hΔ : DifferentiableAt ℝ (lift Δ v) (x,rechart K u x)) (a : V) :
    fderiv ℝ (lift Δ v) (x,rechart K u x) (0,fderiv ℝ K (x,u x) (0,a)) =
      fderiv ℝ K (x,u x) (0,fderiv ℝ (lift Γ v) (x,u x) (0,a)) +
      fderiv ℝ (fderiv ℝ K) (x,u x) (0,a) (v x, lift Γ v (x,u x)) := by
  have h₁ := (hasFDerivAt_const (𝕜 := ℝ) x (u x)).prodMk (hasFDerivAt_id (u x))
  have e : lift Δ v ∘ (fun z => (x,K (x,z))) =ᶠ[𝓝 (u x)]
      fun z => fderiv ℝ K (x,z) (v x,lift Γ v (x,z)) :=
    (h₁.continuousAt.eventually hrel).mono fun _ hp => hp (v x)
  have dK := (hK.differentiableAt two_ne_zero).hasFDerivAt.comp (u x) h₁
  have d₁ := hΔ.hasFDerivAt.comp (u x)
    ((hasFDerivAt_const (𝕜 := ℝ) x (u x)).prodMk dK)
  have d := (hK.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have d₂ := (d.hasFDerivAt.comp (u x) h₁).clm_apply
    ((hasFDerivAt_const (𝕜 := ℝ) (v x) (u x)).prodMk (hΓ.hasFDerivAt.comp (u x) h₁))
  exact DFunLike.congr_fun (d₁.fderiv.symm.trans (e.fderiv_eq.trans d₂.fderiv)) a

/-- The linear connection along a horizontal section is natural under
nonlinear changes of fiber coordinates. Both choices of fiber connection
are arbitrary and can be unrelated. -/
theorem pullback_changeFrame (hK : ContDiffAt ℝ 2 K (x,u x))
    (hu : DifferentiableAt ℝ u x) (h : fderiv ℝ u x = Γ (x,u x))
    (hrel : ∀ᶠ p in 𝓝 (x,u x), RelatedAt K Γ Δ p)
    (hΓ : DifferentiableAt ℝ (lift Γ v) (x,u x))
    (hΔ : DifferentiableAt ℝ (lift Δ v) (x,rechart K u x))
    (hW : DifferentiableAt ℝ W x)
    (A : B × V → V →L[ℝ] V →L[ℝ] V)
    (A' : B × V' → V' →L[ℝ] V' →L[ℝ] V') :
    pullback Δ (rechart K u) A' v (changeFrame K u W) x =
      changeFrame K u (pullback Γ u A v W) x := by
  have h' := flat_rechart (hK.differentiableAt two_ne_zero) hu h hrel.self_of_nhds
  rw [pullback_eq_horizontal h']
  change _ = fderiv ℝ K (x,u x) (0,pullback Γ u A v W x)
  rw [pullback_eq_horizontal h]
  unfold horizontal
  rw [d_changeFrame hK hu hW]
  have e := d_lift_change hK hrel hΓ hΔ (W x)
  change fderiv ℝ (lift Δ v) (x,rechart K u x) (0,changeFrame K u W x) = _ at e
  rw [e, (hK.isSymmSndFDerivAt (by simp)).eq (0,W x), h]
  have hs (a b : V) : ((0 : B), a-b) = (0,a) - (0,b) := by simp
  rw [hs, map_sub]
  simp only [lift]
  abel

end RealChart
end NonlinearBKNMorphism.Linearization
