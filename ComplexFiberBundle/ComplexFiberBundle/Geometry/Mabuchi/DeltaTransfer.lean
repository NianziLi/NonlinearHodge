import ComplexFiberBundle.Geometry.Mabuchi.DeltaMaterial
import ComplexFiberBundle.Geometry.Mabuchi.DeltaIntegral
import ComplexFiberBundle.Geometry.Mabuchi.DeltaHamilton
import ComplexFiberBundle.Geometry.Mabuchi.DeltaLocalDirections

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Manifold Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open Orbit IntegralTransport PotentialConnection GeodesicTrace VolumeComparison
open MongeAmpere Aubin

namespace ComplexFiberBundle.Geometry.Mabuchi.Delta

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    {Ω : Forms n Y} {ρ : ℝ → Forms n Y} {U f g : ℝ → Y → ℝ}
    {u v w : Y → ℝ} {χ : ℝ → ℝ}

variable [CompactSpace Y] [T2Space Y]

namespace Spatial

/-- A spatial directional derivative, read in the chosen coordinates at y. -/
def read (V : Patch n Y → Coord n → Coord n) (u : Y → ℝ) (y : Y) :=
  let c := selectedChart n y
  let x := reader c y
  fderiv ℝ (u ∘ c.param) x (V c x)

variable (V : Patch n Y → Coord n → Coord n)

theorem read_add (hu : SmoothPotential (n := n) u) (hv : SmoothPotential (n := n) v) (y : Y) :
    read V (fun z => u z + v z) y = read V u y + read V v y := by
  let c := selectedChart n y
  obtain ⟨hx,_,_⟩ := readSpec c (selected_mem _)
  exact DFunLike.congr_fun ((patchDiff hu c _ hx).hasFDerivAt.add
    (patchDiff hv c _ hx).hasFDerivAt).fderiv (V c (reader c y))

theorem read_mul (hu : SmoothPotential (n := n) u) (hv : SmoothPotential (n := n) v) (y : Y) :
    read V (fun z => u z * v z) y = u y * read V v y + read V u y * v y := by
  let c := selectedChart n y
  let x := reader c y
  obtain ⟨hx,he,_⟩ := readSpec c (selected_mem _)
  change fderiv ℝ (fun z => (u ∘ c.param) z * (v ∘ c.param) z) x (V c x) =
    u y * fderiv ℝ (v ∘ c.param) x (V c x) + fderiv ℝ (u ∘ c.param) x (V c x) * v y
  rw [fderiv_fun_mul (patchDiff hu c _ hx) (patchDiff hv c _ hx)]
  simp only [add_apply,smul_apply,smul_eq_mul,
    Function.comp_apply,x,he]
  ring

theorem read_comp (hu : SmoothPotential (n := n) u) (hχ : ContDiff ℝ ∞ χ) (y : Y) :
    read V (fun z => χ (u z)) y = deriv χ (u y) * read V u y := by
  let c := selectedChart n y
  let x := reader c y
  obtain ⟨hx,he,_⟩ := readSpec c (selected_mem _)
  have hd := (hχ.differentiable (by simp) ((u ∘ c.param) x)).hasDerivAt
  have hm := DFunLike.congr_fun
    (hd.comp_hasFDerivAt x (patchDiff hu c _ hx).hasFDerivAt).fderiv (V c x)
  rw [smul_apply,smul_eq_mul,
    show (u ∘ c.param) x = u y from congrArg u he] at hm
  exact hm

end Spatial

theorem D_add (hf : SmoothAlong (n := n) univ f) (hg : SmoothAlong (n := n) univ g)
    (t : ℝ) (y : Y) :
    D ρ U (fun s z => f s z + g s z) t y = D ρ U f t y + D ρ U g t y := by
  have ht : timePotential (fun s z => f s z + g s z) t y =
      timePotential f t y + timePotential g t y :=
    ((timeAt hf univ_mem y).add (timeAt hg univ_mem y)).deriv
  have hs : gradientAction (ρ t) (timePotential U t) (fun z => f t z + g t z) y =
      gradientAction (ρ t) (timePotential U t) (f t) y +
      gradientAction (ρ t) (timePotential U t) (g t) y :=
    Spatial.read_add (field (ρ t) (timePotential U t))
      (smoothSlice hf univ_mem) (smoothSlice hg univ_mem) y
  unfold D
  rw [ht,hs]
  ring

theorem D_mul (hf : SmoothAlong (n := n) univ f) (hg : SmoothAlong (n := n) univ g)
    (t : ℝ) (y : Y) :
    D ρ U (fun s z => f s z * g s z) t y =
      f t y * D ρ U g t y + D ρ U f t y * g t y := by
  have ht : timePotential (fun s z => f s z * g s z) t y =
      timePotential f t y * g t y + f t y * timePotential g t y :=
    ((timeAt hf univ_mem y).mul (timeAt hg univ_mem y)).deriv
  have hs : gradientAction (ρ t) (timePotential U t) (fun z => f t z * g t z) y =
      f t y * gradientAction (ρ t) (timePotential U t) (g t) y +
      gradientAction (ρ t) (timePotential U t) (f t) y * g t y :=
    Spatial.read_mul (field (ρ t) (timePotential U t))
      (smoothSlice hf univ_mem) (smoothSlice hg univ_mem) y
  unfold D
  rw [ht,hs]
  ring

theorem D_comp (hf : SmoothAlong (n := n) univ f) (hχ : ContDiff ℝ ∞ χ)
    (t : ℝ) (y : Y) :
    D ρ U (fun s z => χ (f s z)) t y = deriv χ (f t y) * D ρ U f t y := by
  have ht : timePotential (fun s z => χ (f s z)) t y =
      deriv χ (f t y) * timePotential f t y :=
    ((hχ.differentiable (by simp) (f t y)).hasDerivAt.comp t (timeAt hf univ_mem y)).deriv
  have hs : gradientAction (ρ t) (timePotential U t) (fun z => χ (f t z)) y =
      deriv χ (f t y) * gradientAction (ρ t) (timePotential U t) (f t) y :=
    Spatial.read_comp (field (ρ t) (timePotential U t)) (smoothSlice hf univ_mem) hχ y
  unfold D
  rw [ht,hs]
  ring

theorem D_const_mul (hf : SmoothAlong (n := n) univ f) (a t : ℝ) (y : Y) :
    D ρ U (fun s z => a * f s z) t y = a * D ρ U f t y := by
  have he := D_comp (ρ := ρ) (U := U) hf
    (χ := fun x => a * x) (contDiff_const.mul contDiff_id) t y
  rw [((hasDerivAt_id' (f t y)).const_mul a).deriv,mul_one] at he
  exact he

/-- The spatial part of the material derivative in the prescribed patch. -/
abbrev movingW (ρ : ℝ → Forms n Y) (U : ℝ → Y → ℝ) (c : Patch n Y)
    (t : ℝ) (x : Coord n) : Coord n :=
  (1/2 : ℝ) • field (ρ t) (timePotential U t) c x

abbrev movingZ (ρ : ℝ → Forms n Y) (U : ℝ → Y → ℝ) (c : Patch n Y)
    (t : ℝ) (x : Coord n) : Coord n :=
  ZField (ρ t) (timePotential U t) c x

theorem Z_add (hu : SmoothPotential (n := n) u) (hw : SmoothPotential (n := n) w) (y : Y) :
    Z Ω v (fun z => u z + w z) y = Z Ω v u y + Z Ω v w y :=
  Spatial.read_add (ZField Ω v) hu hw y

theorem Z_mul (hu : SmoothPotential (n := n) u) (hw : SmoothPotential (n := n) w) (y : Y) :
    Z Ω v (fun z => u z * w z) y = u y * Z Ω v w y + Z Ω v u y * w y :=
  Spatial.read_mul (ZField Ω v) hu hw y

theorem Z_comp {f : Y → ℝ} (hf : SmoothPotential (n := n) f)
    (hχ : ContDiff ℝ ∞ χ) (y : Y) :
    Z Ω v (fun z => χ (f z)) y = deriv χ (f y) * Z Ω v f y :=
  Spatial.read_comp (ZField Ω v) hf hχ y

theorem Z_const_mul (hu : SmoothPotential (n := n) u) (a : ℝ) (y : Y) :
    Z Ω v (fun z => a * u z) y = a * Z Ω v u y := by
  have he := Z_comp (Ω := Ω) (v := v) hu (χ := fun z => a * z)
    (contDiff_const.mul contDiff_id) y
  rw [((hasDerivAt_id' (u y)).const_mul a).deriv,mul_one] at he
  exact he

theorem ZZ_add (hΩ : Kahler Ω) (hv : SmoothPotential (n := n) v)
    (hu : SmoothPotential (n := n) u) (hw : SmoothPotential (n := n) w) (y : Y) :
    Z Ω v (Z Ω v (fun z => u z + w z)) y = Z Ω v (Z Ω v u) y + Z Ω v (Z Ω v w) y := by
  have he : Z Ω v (fun z => u z + w z) = fun z => Z Ω v u z + Z Ω v w z :=
    funext (Z_add hu hw)
  rw [he]
  exact Z_add (Z_smooth hΩ hv hu) (Z_smooth hΩ hv hw) y

theorem ZZ_const_mul (hΩ : Kahler Ω) (hv : SmoothPotential (n := n) v)
    (hu : SmoothPotential (n := n) u) (a : ℝ) (y : Y) :
    Z Ω v (Z Ω v (fun z => a * u z)) y = a * Z Ω v (Z Ω v u) y := by
  have he : Z Ω v (fun z => a * u z) = fun z => a * Z Ω v u z :=
    funext (Z_const_mul hu a)
  rw [he]
  exact Z_const_mul (Z_smooth hΩ hv hu) a y

theorem ZZ_comp {f : Y → ℝ} (hΩ : Kahler Ω) (hv : SmoothPotential (n := n) v)
    (hf : SmoothPotential (n := n) f) (hχ : ContDiff ℝ ∞ χ) (y : Y) :
    Z Ω v (Z Ω v (fun z => χ (f z))) y =
      deriv (deriv χ) (f y) * (Z Ω v f y)^2 + deriv χ (f y) * Z Ω v (Z Ω v f) y := by
  have he : Z Ω v (fun z => χ (f z)) = fun z => deriv χ (f z) * Z Ω v f z :=
    funext (Z_comp hf hχ)
  have hd := (contDiff_infty_iff_deriv.mp hχ).2
  have hs : SmoothPotential (n := n) (fun z => deriv χ (f z)) :=
    ⟨hd.continuous.comp hf.1,fun c => hd.comp_contDiffOn (hf.2 c)⟩
  rw [he,Z_mul hs (Z_smooth hΩ hv hf),Z_comp hf hd]
  ring

theorem D_chart (hρ : ∀ t, Kahler (ρ t)) (hU : SmoothAlong (n := n) univ U)
    (hf : SmoothAlong (n := n) univ f) (c : Patch n Y) (t : ℝ)
    {x : Coord n} (hx : x ∈ c.dom) :
    D ρ U f t (c.param x) = locD (movingW ρ U c) (fun s => f s ∘ c.param) t x := by
  rw [D,gradient_chart (hρ t) (smoothTime hU univ_mem) (smoothSlice hf univ_mem) c hx,
    locD,movingW,map_smul,smul_eq_mul]
  rfl

theorem Z_local (hρ : ∀ t, Kahler (ρ t)) (hU : SmoothAlong (n := n) univ U)
    (hf : SmoothAlong (n := n) univ f) (c : Patch n Y) (t : ℝ)
    {x : Coord n} (hx : x ∈ c.dom) :
    Z (ρ t) (timePotential U t) (f t) (c.param x) =
      locZ (movingZ ρ U c) (fun s => f s ∘ c.param) t x :=
  Z_chart (hρ t) (smoothTime hU univ_mem) (smoothSlice hf univ_mem) c hx

theorem DD_chart (hρ : ∀ t, Kahler (ρ t)) (hr : Regular ρ)
    (hU : SmoothAlong (n := n) univ U) (hf : SmoothAlong (n := n) univ f)
    (c : Patch n Y) (t : ℝ) {x : Coord n} (hx : x ∈ c.dom) :
    D ρ U (D ρ U f) t (c.param x) =
      locD (movingW ρ U c) (locD (movingW ρ U c) (fun s => f s ∘ c.param)) t x := by
  rw [D_chart hρ hU (smooth_D hU hρ hr hf) c t hx]
  apply locD_congr
  filter_upwards [prod_mem_nhds (univ_mem : univ ∈ 𝓝 t) (c.openDom.mem_nhds hx)] with p hp
  exact D_chart hρ hU hf c p.1 hp.2

theorem ZZ_chart (hρ : ∀ t, Kahler (ρ t)) (hU : SmoothAlong (n := n) univ U)
    (hf : SmoothAlong (n := n) univ f) (c : Patch n Y) (t : ℝ)
    {x : Coord n} (hx : x ∈ c.dom) :
    Z (ρ t) (timePotential U t) (Z (ρ t) (timePotential U t) (f t)) (c.param x) =
      locZ (movingZ ρ U c) (locZ (movingZ ρ U c) (fun s => f s ∘ c.param)) t x := by
  have hv := smoothTime hU (t := t) univ_mem
  have hs := smoothSlice hf (t := t) univ_mem
  rw [Z_chart (hρ t) hv (Z_smooth (hρ t) hv hs) c hx]
  have he : Z (ρ t) (timePotential U t) (f t) ∘ c.param =ᶠ[𝓝 x]
      locZ (movingZ ρ U c) (fun s => f s ∘ c.param) t := by
    filter_upwards [c.openDom.mem_nhds hx] with z hz using Z_local hρ hU hf c t hz
  rw [he.fderiv_eq]
  rfl

theorem DD_add (hρ : ∀ t, Kahler (ρ t)) (hr : Regular ρ)
    (hU : SmoothAlong (n := n) univ U) (hf : SmoothAlong (n := n) univ f)
    (hg : SmoothAlong (n := n) univ g) (t : ℝ) (y : Y) :
    D ρ U (D ρ U (fun s z => f s z + g s z)) t y =
      D ρ U (D ρ U f) t y + D ρ U (D ρ U g) t y := by
  have he : D ρ U (fun s z => f s z + g s z) = fun s z => D ρ U f s z + D ρ U g s z :=
    funext fun s => funext (D_add hf hg s)
  rw [he]
  exact D_add (smooth_D hU hρ hr hf) (smooth_D hU hρ hr hg) t y

theorem DD_const_mul (hρ : ∀ t, Kahler (ρ t)) (hr : Regular ρ)
    (hU : SmoothAlong (n := n) univ U) (hf : SmoothAlong (n := n) univ f)
    (a t : ℝ) (y : Y) :
    D ρ U (D ρ U (fun s z => a * f s z)) t y = a * D ρ U (D ρ U f) t y := by
  have he : D ρ U (fun s z => a * f s z) = fun s z => a * D ρ U f s z :=
    funext fun s => funext (D_const_mul hf a s)
  rw [he]
  exact D_const_mul (smooth_D hU hρ hr hf) a t y

theorem DD_comp (hρ : ∀ t, Kahler (ρ t)) (hr : Regular ρ)
    (hU : SmoothAlong (n := n) univ U) (hf : SmoothAlong (n := n) univ f)
    (hχ : ContDiff ℝ ∞ χ) (t : ℝ) (y : Y) :
    D ρ U (D ρ U (fun s z => χ (f s z))) t y =
      deriv (deriv χ) (f t y) * (D ρ U f t y)^2 + deriv χ (f t y) * D ρ U (D ρ U f) t y := by
  have he : D ρ U (fun s z => χ (f s z)) = fun s z => deriv χ (f s z) * D ρ U f s z :=
    funext fun s => funext (D_comp hf hχ s)
  have hd := (contDiff_infty_iff_deriv.mp hχ).2
  have hs : SmoothAlong (n := n) univ (fun s z => deriv χ (f s z)) :=
    fun c => hd.comp_contDiffOn (hf c)
  rw [he,D_mul hs (smooth_D hU hρ hr hf),D_comp hf hd]
  ring

end ComplexFiberBundle.Geometry.Mabuchi.Delta
end
