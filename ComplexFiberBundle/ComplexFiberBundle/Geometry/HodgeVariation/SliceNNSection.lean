import ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
import ComplexFiberBundle.Geometry.HodgeVariation.CompatibleSection

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A submersion respecting two integrable complex structures admits a local
section through the prescribed point, holomorphic in the original structures. -/
theorem localSection {m n : ℕ} (A : X ≃L[ℝ] (Fin m → ℂ)) (B : Y ≃L[ℝ] (Fin n → ℂ))
    {U : Set X} {V : Set Y} {J : X → X →L[ℝ] X} {K : Y → Y →L[ℝ] Y} {p : X}
    (ho : IsOpen U) (hp : p ∈ U) (hJ : ContDiffOn ℝ ∞ J U)
    (hs : ∀ q ∈ U, ∀ v, J q (J q v) = -v)
    (hn : ∀ q ∈ U, ∀ v w, nijenhuis J q v w = 0)
    {f : X → Y} (ho' : IsOpen V) (hp' : f p ∈ V) (hK : ContDiffOn ℝ ∞ K V)
    (hs' : ∀ q ∈ V, ∀ v, K q (K q v) = -v)
    (hn' : ∀ q ∈ V, ∀ v w, nijenhuis K q v w = 0)
    (hf : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ f x ∧
      ∀ v, fderiv ℝ f x (J x v) = K (f x) (fderiv ℝ f x v))
    (hu : Function.Surjective (fderiv ℝ f p)) :
    ∃ g : Y → X, g (f p) = p ∧ ∀ᶠ y in 𝓝 (f p),
      g y ∈ U ∧ f (g y) = y ∧ ContDiffAt ℝ ∞ g y ∧
        ∀ v, fderiv ℝ g y (K y v) = J (g y) (fderiv ℝ g y v) := by
  obtain ⟨C,hc,hcU,hC⟩ := complexCoordinates A ho hp hJ hs hn
  obtain ⟨D,hd,_,hD⟩ := complexCoordinates B ho' hp' hK hs' hn'
  let j := fun x v => J x v
  let k := fun y v => K y v
  let I₁ := fun (_ v : Fin m → ℂ) => Complex.I • v
  let I₂ := fun (_ v : Fin n → ℂ) => Complex.I • v
  have hci (z) (hz : z ∈ C.target) : Respects I₁ j C.symm z := by
    have hx := C.map_target hz
    have h : Respects j I₁ C (C.symm z) := ⟨(hC _ hx).1, (hC _ hx).2.2⟩
    have hi := Respects.inv C hx h (hC _ hx).2.1
    rwa [C.right_inv hz] at hi
  have hdo (y) (hy : y ∈ D.source) : Respects k I₂ D y :=
    ⟨(hD _ hy).1, (hD _ hy).2.2⟩
  let F := D ∘ f ∘ C.symm
  have ht : Tendsto C.symm (𝓝 (C p)) (𝓝 p) := by
    simpa only [C.left_inv hc] using (C.continuousAt_symm (C.map_source hc)).tendsto
  have ht' : Tendsto f (𝓝 p) (𝓝 (f p)) := hf.self_of_nhds.1.continuousAt
  have hF : ∀ᶠ z in 𝓝 (C p), Respects I₁ I₂ F z := by
    filter_upwards [C.open_target.mem_nhds (C.map_source hc), ht.eventually hf,
      (ht'.comp ht).eventually (D.open_source.eventually_mem hd)] with z hz hz' hz''
    have hy : Respects j k f (C.symm z) := hz'
    exact (hdo _ hz'').comp (hy.comp (hci z hz))
  have dF : Function.Surjective (fderiv ℝ F (C p)) := by
    have h₁ := (hC _ hc).2.1.differentiableAt (by simp)
    have h₂ : DifferentiableAt ℝ f (C.symm (C p)) := by
      rw [C.left_inv hc]
      exact hf.self_of_nhds.1.differentiableAt (by simp)
    have h₃ : DifferentiableAt ℝ D ((f ∘ C.symm) (C p)) := by
      rw [Function.comp_apply, C.left_inv hc]
      exact (hD _ hd).1.differentiableAt (by simp)
    unfold F
    rw [fderiv_comp _ h₃ (h₂.comp _ h₁), fderiv_comp _ h₂ h₁, Function.comp_apply,
      C.left_inv hc]
    have h₄ := (Respects.rightInverse D hd (hD _ hd).1 (hD _ hd).2.1).surjective
    have h₅ := (Respects.leftInverse C hc (hC _ hc).1 (hC _ hc).2.1).surjective
    exact h₄.comp (hu.comp h₅)
  have dF' : Function.Surjective (fderiv ℂ F (C p)) := by
    intro w
    obtain ⟨v,hv⟩ := dF w
    exact ⟨v,(hF.self_of_nhds.complex.2 v).trans hv⟩
  obtain ⟨s,hs₀,hs₁⟩ := ordinarySection (hF.mono fun _ h => h.complex.1) dF'
  have hFp : F (C p) = D (f p) := by simp only [F, Function.comp_apply, C.left_inv hc]
  rw [hFp] at hs₀ hs₁
  let g := C.symm ∘ s ∘ D
  have hg : g (f p) = p := by simp only [g, Function.comp_apply, hs₀, C.left_inv hc]
  have hst : Tendsto s (𝓝 (D (f p))) (𝓝 (C p)) := by
    simpa only [hs₀] using hs₁.self_of_nhds.2.1.continuousAt.tendsto
  have hsd := hst.comp (D.continuousAt hd).tendsto
  have hfd : Tendsto (f ∘ g) (𝓝 (f p)) (𝓝 (f p)) := ht'.comp (ht.comp hsd)
  refine ⟨g, hg, ?_⟩
  filter_upwards [D.open_source.mem_nhds hd,
    (D.continuousAt hd).tendsto.eventually hs₁,
    hsd.eventually (C.open_target.eventually_mem (C.map_source hc)),
    hfd.eventually (D.open_source.eventually_mem hd)] with y hy hy' hz hz'
  have hsy : Respects I₂ I₁ s (D y) := hy'.2
  have hgy : Respects k j g y := (hci _ hz).comp (hsy.comp (hdo _ hy))
  exact ⟨hcU (C.map_target hz), D.injOn hz' hy hy'.1, hgy⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
