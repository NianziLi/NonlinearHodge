import NonlinearBKNMorphism.Geometry.Subfibrations.BottVertical

/-!
Comparison with the coordinate operator of Lemma 5.11.
For a variable vertical coefficient b the term with derivative of the
frame vanishes, leaving exactly the mixed derivative of b.
-/

noncomputable section
open Filter
open scoped ContDiff Topology
open NzLean.DifferentialGeometry.Lemma232 NzLean.ComplexGeometry.AssociatedBundle
open NonlinearHodge.PaperGeometry.LocalDolbeault

namespace NonlinearBKNMorphism.Subfibrations.Bott

universe u
variable {A B V : Type u}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedSpace ℂ A] [IsScalarTower ℝ ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    {p : A →L[ℂ] B} {Γ : B × V → V} {u Z : A → V} {x : A} {c : A → A}

local notation "ii" => Complex.I

theorem verticalDbar_pushed (hu : ContDiffAt ℝ 2 u x) (hg : DifferentiableAt ℝ Γ (p x,u x))
    (hI : ∀ᶠ y in 𝓝 x, ∀ v, p v = 0 →
      fderiv ℝ u y (ii • v) = ii • fderiv ℝ u y v)
    {w : A} (hp : ∀ᶠ y in 𝓝 x, delta false u y w = Γ (p y, u y))
    (hc : DifferentiableAt ℝ c x) (hv : ∀ᶠ y in 𝓝 x, p (c y) = 0)
    (he : pushed u c =ᶠ[𝓝 x] Z) :
    verticalDbar p Γ u Z x w = fderiv ℝ u x (mixed c x w) := by
  have hz (v : A) : p (fderiv ℝ c x v) = 0 := by
    have h : p.restrictScalars ℝ ∘ c =ᶠ[𝓝 x] (fun _ => 0) := hv
    have hd := h.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ (p.restrictScalars ℝ).differentiableAt hc,
      (p.restrictScalars ℝ).fderiv,fderiv_const_apply] at hd
    exact DFunLike.congr_fun hd v
  have hr := ((hu.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).hasFDerivAt
  have hf : (fun y => delta true u y (c x)) =ᶠ[𝓝 x] fun y => fderiv ℝ u y (c x) :=
    hI.mono fun _ hy => vertical_differential (hy _ hv.self_of_nhds)
  have h (v : A) : fderiv ℝ Z x v = fderiv ℝ u x (fderiv ℝ c x v) +
      fderiv ℝ (fun y => delta true u y (c x)) x v := by
    unfold pushed at he
    rw [← he.fderiv_eq,hf.fderiv_eq,(hr.clm_apply hc.hasFDerivAt).fderiv,
      (hr.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (c x) x)).fderiv]
    simp
  have hd : delta false Z x w = fderiv ℝ u x (mixed c x w) +
      delta false (fun y => delta true u y (c x)) x w := by
    unfold delta
    rw [h,h,splitC_add]
    congr 1
    unfold mixed
    rw [map_smul (fderiv ℝ u x) ((2 : ℝ)⁻¹),map_add (fderiv ℝ u x),hI.self_of_nhds _ (hz _)]
    change (2 : ℂ)⁻¹ • (fderiv ℝ u x (fderiv ℝ c x w) +
      ii • fderiv ℝ u x (fderiv ℝ c x (ii • w))) = _
    rw [show (2 : ℂ)⁻¹ = (2 : ℝ)⁻¹ • (1 : ℂ) by rw [Complex.real_smul]; norm_num,
      smul_assoc,one_smul]
  have h₀ := relativeFrame_dbar hu hg hv.self_of_nhds
    (hI.self_of_nhds _ hv.self_of_nhds) hp
  unfold verticalDbar at h₀ ⊢
  dsimp only at h₀
  have he' : fderiv ℝ u x (c x) = Z x := he.eq_of_nhds
  rw [hf.eq_of_nhds,he'] at h₀
  rw [hd,sub_eq_zero.mp h₀,add_sub_cancel_right]

end NonlinearBKNMorphism.Subfibrations.Bott
