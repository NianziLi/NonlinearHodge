import ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent

noncomputable section
open Complex Filter
open scoped Topology ComplexConjugate

namespace ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue

set_option maxHeartbeats 2400000

/-- At one point and after applying a complex linear functional,
evaluate the fixed connection with coefficient
A + λ⁻¹η + λη* on the complex number representing a real vector. -/
def fixed (a b η κ : ℂ) (r : ℝ) (v : ℂ) : ℂ :=
  (a + (r : ℂ)⁻¹ * η) * v + (b + r * κ) * conj v

/-- Along the varying complex structure j(t), the function u(t)
records j(t) applied to the real coordinate vector 1. -/
def barPart (u : ℝ → ℂ) (D : ℂ → ℂ) (t : ℝ) : ℂ :=
  (D 1 + I * D (u t)) / 2

def holPart (u : ℝ → ℂ) (D : ℂ → ℂ) (t : ℝ) : ℂ :=
  (D 1 - I * D (u t)) / 2

/-- The two rescaled type derivatives. The raw Dolbeault coefficient
is multiplied by 2i. On the marked Higgs side Φ = −2iη. -/
def rees (u : ℝ → ℂ) (a b η κ : ℂ) (r : ℝ) : ℂ × ℂ :=
  (2 * I * r * deriv (barPart u (fixed a b η κ r)) 0,
    -(2 * I) * r * deriv (fun t => (r:ℂ) * holPart u (fixed a b η κ r) t) 0)

theorem fixed_deriv {u : ℝ → ℂ} {μ : ℂ} (hu : HasDerivAt u μ 0)
    (a b η κ : ℂ) (r : ℝ) :
    HasDerivAt (fun t => fixed a b η κ r (u t)) (fixed a b η κ r μ) 0 := by
  have hc : HasDerivAt (fun t => conj (u t)) (conj μ) 0 :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hu
  exact (hu.const_mul _).add (hc.const_mul _)

theorem rees_eq {u : ℝ → ℂ} {μ : ℂ} (hu : HasDerivAt u μ 0)
    (a b η κ : ℂ) (r : ℝ) (hr : r ≠ 0) :
    let V := (r * a + η) * μ + (r * b + r * r * κ) * conj μ
    rees u a b η κ r = (-V,-(r:ℂ) * V) := by
  let D := fixed a b η κ r
  have hd := (fixed_deriv hu a b η κ r).const_mul I
  have h₁ : HasDerivAt (barPart u D) (I * D μ / 2) 0 :=
    (hd.const_add (D 1)).div_const 2
  have h₂ : HasDerivAt (holPart u D) (-(I * D μ) / 2) 0 :=
    (hd.const_sub (D 1)).div_const 2
  unfold rees
  erw [h₁.deriv,(h₂.const_mul (r:ℂ)).deriv]
  dsimp only [D,fixed]
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  apply Prod.ext <;> dsimp only <;> field_simp <;> ring_nf <;>
    simp only [I_sq] <;> ring

theorem rees_limit {u : ℝ → ℂ} {μ : ℂ} (hu : HasDerivAt u μ 0)
    (a b η κ : ℂ) :
    Tendsto (rees u a b η κ) (𝓝[>] (0 : ℝ)) (𝓝 (-(η * μ),0)) := by
  let V : ℝ → ℂ := fun r => (r * a + η) * μ + (r * b + r * r * κ) * conj μ
  let G : ℝ → ℂ × ℂ := fun r => (-(V r),-(r:ℂ) * V r)
  have h : Continuous G := by unfold G V; fun_prop
  have hg : G 0 = (-(η * μ),0) := by simp [G,V]
  have ht : Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 (-(η * μ),0)) :=
    hg ▸ h.continuousAt.continuousWithinAt
  exact ht.congr' ((eventually_mem_nhdsWithin).mono fun r hr =>
    (rees_eq hu a b η κ r (ne_of_gt hr)).symm)

end ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue
end