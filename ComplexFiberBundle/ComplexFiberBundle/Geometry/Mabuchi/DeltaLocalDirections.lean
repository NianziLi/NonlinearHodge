import ComplexFiberBundle.Geometry.KahlerFibrations.CscKRealCoordinates

noncomputable section
open Filter Set
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.Delta

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {x : Coord n} {t : ℝ}

/-- The time derivative in a moving frame. -/
def locD (W : ℝ → Coord n → Coord n) (l : ℝ → Coord n → ℝ) (t : ℝ) (x : Coord n) :=
  deriv (fun s => l s x) t - fderiv ℝ (l t) x (W t x)

/-- The spatial derivative in a time-dependent direction. -/
def locZ (Z : ℝ → Coord n → Coord n) (l : ℝ → Coord n → ℝ) (t : ℝ) (x : Coord n) :=
  fderiv ℝ (l t) x (Z t x)

variable {l f : ℝ → Coord n → ℝ}

theorem locZ_fderiv (Z : ℝ → Coord n → Coord n)
    (h : DifferentiableAt ℝ (fun p : ℝ × Coord n => l p.1 p.2) (t,x)) :
    locZ Z l t x = fderiv ℝ (fun p : ℝ × Coord n => l p.1 p.2) (t,x) (0,Z t x) := by
  exact DFunLike.congr_fun (h.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).fderiv (Z t x)

theorem locD_fderiv (W : ℝ → Coord n → Coord n)
    (h : DifferentiableAt ℝ (fun p : ℝ × Coord n => l p.1 p.2) (t,x)) :
    locD W l t x = fderiv ℝ (fun p : ℝ × Coord n => l p.1 p.2) (t,x) (1,-W t x) := by
  have h₁ : HasDerivAt (fun s : ℝ => (s,x)) ((1:ℝ),(0:Coord n)) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
  have h₀ := h.hasFDerivAt.comp_hasDerivAt t h₁
  have h₂ : deriv (fun s => l s x) t =
      fderiv ℝ (fun p : ℝ × Coord n => l p.1 p.2) (t,x) (1,0) :=
    h₀.deriv
  change deriv (fun s => l s x) t - locZ W l t x = _
  rw [h₂,locZ_fderiv W h,← map_sub]
  simp

theorem locD_congr (W : ℝ → Coord n → Coord n)
    (h : ∀ᶠ p in 𝓝 (t,x), l p.1 p.2 = f p.1 p.2) :
    locD W l t x = locD W f t x := by
  have ht : (fun s => l s x) =ᶠ[𝓝 t] fun s => f s x :=
    (continuousAt_id.prodMk continuousAt_const).eventually h
  have hx : l t =ᶠ[𝓝 x] f t := (continuousAt_const.prodMk continuousAt_id).eventually h
  rw [locD,locD,ht.deriv_eq,hx.fderiv_eq]

theorem locZ_congr (Z : ℝ → Coord n → Coord n)
    (h : ∀ᶠ p in 𝓝 (t,x), l p.1 p.2 = f p.1 p.2) :
    locZ Z l t x = locZ Z f t x := by
  have hx : l t =ᶠ[𝓝 x] f t := (continuousAt_const.prodMk continuousAt_id).eventually h
  rw [locZ,locZ,hx.fderiv_eq]

end ComplexFiberBundle.Geometry.Mabuchi.Delta
end
