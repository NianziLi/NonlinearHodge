import ComplexFiberBundle.Geometry.HodgeVariation.SpatialDefect

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet

variable {ι Z α : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [Fintype α] {W : α → Set ℂ} {μ : ∀ a, Measure (W a)} {n : ℕ}

abbrev JetSpace {α : Type*} [Fintype α] {W : α → Set ℂ} (μ : ∀ a, Measure (W a))
    (n : ℕ) := PiLp 2 (fun a => PiLp 2 (fun _ : Index n => Lp ℂ 2 (μ a)))

def Rows (i : α → ι) (l : α → (ℂ × Z) × Z →L[ℂ] ℂ) (y : JetSpace μ n)
    (f : ι → ℂ → (ℂ × Z) × Z) : Prop :=
  ∀ a r, ∀ᵐ z : W a ∂(μ a), y a r z = spatial (dirs r) (fun x => l a (f (i a) x)) z.val

variable {i : α → ι} {l : α → (ℂ × Z) × Z →L[ℂ] ℂ}
  {y y' : JetSpace μ n} {f g t : ι → ℂ → (ℂ × Z) × Z}

theorem Rows.zero (hf : Rows i l y f)
    (hz : ∀ a, ∀ z ∈ W a, ∀ᶠ w in 𝓝 z, f (i a) w = 0) : y = 0 := by
  ext a r
  filter_upwards [hf a r,Lp.coeFn_zero ℂ 2 (μ a)] with z he ho
  refine he.trans (Eq.trans ?_ (Eq.symm ho))
  have hw : (fun x => l a (f (i a) x)) =ᶠ[𝓝 z.val] fun _ => 0 := by
    filter_upwards [hz a z.val z.property] with w hw
    rw [hw,map_zero]
  exact (spatial_congr hw _).trans (spatial_zero _)

theorem Rows.defect (hf : Rows i l y f) (hg : Rows i l y' g)
    (ht : ∀ a, ∀ z ∈ W a, ∀ᶠ w in 𝓝 z,
      ContDiffAt ℝ ∞ (f (i a)) w ∧ ContDiffAt ℝ ∞ (g (i a)) w ∧
      t (i a) w = Complex.I • f (i a) w - g (i a) w) :
    Rows i l (Complex.I • y - y') t := by
  intro a r
  change ∀ᵐ z : W a ∂(μ a), (Complex.I • y a r - y' a r : Lp ℂ 2 (μ a)) z = _
  filter_upwards [hf a r,hg a r,Lp.coeFn_sub (Complex.I • y a r) (y' a r),
    Lp.coeFn_smul Complex.I (y a r)] with z h₁ h₂ h₃ h₄
  let p := fun w => l a (f (i a) w)
  let q := fun w => l a (g (i a) w)
  have hd := ht a _ z.property
  have hm : ContDiff ℝ ∞ (l a) := (l a).contDiff.restrict_scalars ℝ
  have hp : ∀ᶠ w in 𝓝 z.val, ContDiffAt ℝ ∞ p w :=
    hd.mono fun w hw => hm.contDiffAt.comp w hw.1
  have hq : ∀ᶠ w in 𝓝 z.val, ContDiffAt ℝ ∞ q w :=
    hd.mono fun w hw => hm.contDiffAt.comp w hw.2.1
  have he : (fun w => l a (t (i a) w)) =ᶠ[𝓝 z.val] fun w => Complex.I • p w - q w := by
    filter_upwards [hd] with w hw
    rw [hw.2.2,map_sub,map_smul]
  rw [h₃,Pi.sub_apply,h₄,Pi.smul_apply,h₁,h₂,spatial_congr he,spatial_defect hp hq]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet
end
