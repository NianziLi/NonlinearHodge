import ComplexFiberBundle.Geometry.HodgeVariation.FiberFormDerivative
import ComplexFiberBundle.Geometry.HodgeVariation.BlockSection
import ComplexFiberBundle.Analysis.ComplexAnalysis.RealComplexDerivative

noncomputable section
open Set Filter
open scoped ContDiff Topology
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Block

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E Z B T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup T] [NormedSpace ℂ T]

section

variable {π : B →L[ℂ] T} {s : B → E} {p : B} {u : B}
    {J : T × E → E →L[ℝ] E} {Φ : T × E → E →L[ℝ] Z}

/-- Differentiate the block holomorphicity equation in a direction tangent
to the fibers of the parameter projection. -/
private theorem section_mixed (hπ : π u = 0) (hs : ContDiffAt ℝ ∞ s p)
    (hj : DifferentiableAt ℝ J (π p,s p))
    (hCR : ∀ᶠ q in 𝓝 p, ∀ v, fderiv ℝ s q (Complex.I • v) =
      J (π q,s q) (fderiv ℝ s q v)) (v : B) :
    fderiv ℝ (fderiv ℝ s) p (Complex.I • v) u =
      J (π p,s p) (fderiv ℝ (fderiv ℝ s) p v u) +
        fderiv ℝ J (π p,s p) (0,fderiv ℝ s p u) (fderiv ℝ s p v) := by
  have hd := (d2 hs).hasFDerivAt
  have dq := (π.restrictScalars ℝ).hasFDerivAt.prodMk
    (hs.differentiableAt (by simp)).hasFDerivAt
  have dj := hj.hasFDerivAt.comp p dq
  have L := hd.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (Complex.I • v) p)
  have R := dj.clm_apply (hd.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v p))
  have he := L.unique (R.congr_of_eventuallyEq (hCR.mono fun _ h => h v))
  have h := DFunLike.congr_fun he u
  rw [symD hs (Complex.I • v) u,symD hs v u]
  simpa [hπ] using h

private theorem form_directions (π : B →L[ℂ] T) (u : B)
    (hs : ContDiffAt ℝ ∞ s p) (hp : DifferentiableAt ℝ Φ (π p,s p)) :
    let f := fun q => Φ (π q,s q) (fderiv ℝ s q u)
    DifferentiableAt ℝ f p ∧ ∀ v, fderiv ℝ f p v =
      Φ (π p,s p) (fderiv ℝ (fderiv ℝ s) p v u) +
        fderiv ℝ Φ (π p,s p) (π v,fderiv ℝ s p v) (fderiv ℝ s p u) := by
  intro f
  have hd := (d2 hs).hasFDerivAt
  have dq := (π.restrictScalars ℝ).hasFDerivAt.prodMk
    (hs.differentiableAt (by simp)).hasFDerivAt
  have df := (hp.hasFDerivAt.comp p dq).clm_apply
    (hd.clm_apply (hasFDerivAt_const (𝕜 := ℝ) u p))
  refine ⟨df.differentiableAt,fun v => ?_⟩
  simpa [f,Function.comp_def] using DFunLike.congr_fun df.fderiv v

private theorem split_derivative {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : T × E → Y} {t : T} {x : E}
    (hf : DifferentiableAt ℝ f (t,x)) (v : T) (w : E) :
    fderiv ℝ f (t,x) (v,w) = fderiv ℝ (fun y => f (y,x)) t v +
      fderiv ℝ (fun y => f (t,y)) x w := by
  have h₁ := hf.hasFDerivAt.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x)
  have h₂ := hf.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
  have h₁' : fderiv ℝ (fun y => f (y,x)) t v = fderiv ℝ f (t,x) (v,0) :=
    DFunLike.congr_fun h₁.fderiv v
  have h₂' : fderiv ℝ (fun y => f (t,y)) x w = fderiv ℝ f (t,x) (0,w) :=
    DFunLike.congr_fun h₂.fderiv w
  rw [h₁',h₂',← map_add]
  simp

/-- The relative coefficient of a moving trivialization is complex
differentiable if the complex structure has no mixed block and the
parameter derivative of the one-form is complex linear. -/
private theorem form_hol (hπ : π u = 0) (hs : ContDiffAt ℝ ∞ s p)
    (hj : DifferentiableAt ℝ J (π p,s p)) (hp : DifferentiableAt ℝ Φ (π p,s p))
    (hCR : ∀ᶠ q in 𝓝 p, ∀ v, fderiv ℝ s q (Complex.I • v) =
      J (π q,s q) (fderiv ℝ s q v))
    (ht : ∀ v r, fderiv ℝ (fun t => Φ (t,s p)) (π p) (Complex.I • v) r =
      Complex.I • fderiv ℝ (fun t => Φ (t,s p)) (π p) v r)
    (hx : ∀ a b, Φ (π p,s p) (J (π p,s p) a) = Complex.I • Φ (π p,s p) a ∧
      fderiv ℝ (fun x => Φ (π p,x)) (s p) (J (π p,s p) a) b +
        Φ (π p,s p) (fderiv ℝ (fun x => J (π p,x)) (s p) b a) =
        Complex.I • fderiv ℝ (fun x => Φ (π p,x)) (s p) a b) :
    DifferentiableAt ℂ (fun q => Φ (π q,s q) (fderiv ℝ s q u)) p := by
  obtain ⟨df,hf⟩ := form_directions π u hs hp
  apply NonlinearHodge.PaperGeometry.differentiableAt_complex_of_real df
  intro v
  have hd := section_mixed hπ hs hj hCR v
  rw [split_derivative hj, map_zero,zero_add] at hd
  rw [hf,hf,hd,map_add,(hx _ 0).1,split_derivative hp,split_derivative hp,
    add_apply,add_apply,
    map_smul,hCR.self_of_nhds v,ht,smul_add,smul_add]
  rw [← (hx _ _).2]
  abel

end

variable {n : ℕ} {G P S ι η F : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace P] [TopologicalSpace S] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A : Atlas P E S G ι} {H : Charts G Z η} {e : η}

/-- A block holomorphic section reads the fiberwise holomorphic Higgs
field as a jointly holomorphic coefficient in the curve and parameter
variables. The derivative in the parameter direction holds the real
principal coordinate fixed. -/
theorem coeff_holomorphic {u : Coord n → FixedTensor ι E Z} {σ : ℂ × Coord n → P}
    {x : ℂ × Coord n} {i : ι}
    (h : fixedPair A H e F (u x.2)) (hs : ∀ᶠ y in 𝓝 x, SectionAt A u σ y)
    (hi : σ x ∈ (A.c i).source)
    (hj : DifferentiableAt ℝ (fun q : Coord n × E => (u q.1).J i q.2) (x.2,A.c i (σ x)))
    (hp : DifferentiableAt ℝ (fun q : Coord n × E => (u q.1).Φ i q.2) (x.2,A.c i (σ x)))
    (ht : ∀ v r, fderiv ℝ (fun t => (u t).Φ i (A.c i (σ x))) x.2 (Complex.I • v) r =
      Complex.I • fderiv ℝ (fun t => (u t).Φ i (A.c i (σ x))) x.2 v r) :
    DifferentiableAt ℂ (coeff A u i σ) x := by
  have hx := hs.self_of_nhds
  apply form_hol (π := ContinuousLinearMap.snd ℂ ℂ (Coord n)) (u := (1,0))
    (s := A.c i ∘ σ) (p := x) (J := fun q => (u q.1).J i q.2)
    (Φ := fun q => (u q.1).Φ i q.2) rfl (hx.2 i hi).1 hj hp _ ht
    (Exponential.fiber_form_derivative h ((A.c i).map_source hi))
  filter_upwards [hs,hx.1.eventually ((A.c i).open_source.eventually_mem hi)] with y hy hy'
  exact (hy.2 i hy').2

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Block
end
