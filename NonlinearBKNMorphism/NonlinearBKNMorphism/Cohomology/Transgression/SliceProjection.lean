import NonlinearBKNMorphism.Cohomology.Transgression.SlicePush
import NonlinearBKNMorphism.Cohomology.Transgression.HorizontalPower
import NonlinearBKNMorphism.Cohomology.Transgression.GeometricDegree

/-!
# Comparison of the intrinsic pushforward with compact fiber integrals

The symplectic horizontal distribution identifies the coefficient of
the next exterior power. Combining this with the density of the top
power gives both the volume and the transgressed form on a fiber.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.FiberAtlas

open Set MeasureTheory Filter Coupling.Global MetricTensor SubmersionAtlas
open scoped Manifold ContDiff Topology

variable {B V X S Y : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    [FiniteDimensional ℂ V] [TopologicalSpace X] [ChartedSpace (B × V) X]
    [TopologicalSpace S] [ChartedSpace B S] [TopologicalSpace Y] [ChartedSpace V Y]
    [IsManifold 𝓘(ℂ,V) 1 Y] [MeasurableSpace B] [MeasurableSpace X] [MeasurableSpace V]
    [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    [T2Space X] [CompactSpace Y] [Nonempty Y]
    {f : X → S} {s : S} {O : Subfibrations.TwoForm (B × V) X}
    {e : Module.Basis (Fin (2 * Module.finrank ℂ V)) ℝ V}

local instance : FiniteDimensional ℝ V := Module.Finite.trans (R := ℝ) ℂ V
local notation "m" => Module.finrank ℂ V

variable (A : FiberAtlas f e O) (F : FiberSlice V Y f s O)
    (hf : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ f)

include hf

/-- The degree-zero pushforward equals the integral of the actual
top power of the Hermitian form on the fiber. -/
theorem volume_eq_slice : A.volume O s = F.volume := by
  have ho := A.orients s
  rw [A.volume_apply ho.1]
  have h := fiberIntegral_slice F hf (A.mem s) (ho.volume_regular ho.1)
    (fun _ => 1) (fun i y _ => (mul_one _).symm)
  simpa only [fiberVolume,FiberSlice.volume,integral_const,smul_eq_mul,mul_one] using h.2

variable (L : X → B →L[ℝ] B × V)
    (hr : ∀ x a, D (B × V) B f x (L x a) = a)
    (orth : ∀ x a v, D (B × V) B f x v = 0 → val O x ![L x a,v] = 0)

include hr orth

omit [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] [T2Space X]
    [CompactSpace Y] [Nonempty Y] in
private theorem slice_pair (u v : B) (i : Fin (A.atlas s).count) (y : Y)
    (hy : F.incl y ∈ ((A.atlas s).patch i).chart.source) :
    (A.atlas s).pairCoeff e O O (D B B (A.q s) s u) (D B B (A.q s) s v) i
          (((A.atlas s).patch i).chart (F.incl y)) =
      (A.atlas s).volumeCoeff e O O i (((A.atlas s).patch i).chart (F.incl y)) *
        F.powerCoeff L u v y := by
  let P := A.atlas s
  let q := A.q s
  let c := (P.patch i).chart
  let x := F.incl y
  let K := D (B × V) (B × V) c.symm (c x)
  let d := D (B × V) B f x
  let R := D B B q s
  have hy' : x ∈ c.source := hy
  have hb : (c x).1 = q s := (P.projects i x hy').trans (congrArg q (F.projects y))
  have hd (w : B × V) : d (K w) = D B B q.symm (q s) w.1 := by
    have t := P.inverse_projects_D hf (A.inverse s) i (c.map_source hy')
      (hb.symm ▸ q.map_source (A.mem s)) w
    change D (B × V) B f (c.symm (c x)) (K w) = D B B q.symm (c x).1 w.1 at t
    rw [c.left_inv hy',hb] at t
    exact t
  have hL (b : B) : d (K (R b,0)) = b :=
    (hd _).trans (chartInverse_forward q (A.forward s) (A.inverse s) s (A.mem s) b)
  have hs : Function.Surjective d := fun b => ⟨L x b,hr x b⟩
  have hdim : Module.finrank ℝ (LinearMap.ker d.toLinearMap) = 2*m := by
    have eq := d.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_prod] at eq
    rw [Nat.add_left_cancel eq, ← Module.finrank_mul_finrank ℝ ℂ V, Complex.finrank_real_complex]
  let w := fun j => K (0,e j)
  have hw (j : Fin (2*m)) : d (w j) = 0 := (hd _).trans (map_zero _)
  have alg := horizontal_power (val O x) d (L x) (hr x) (orth x) hdim w hw
    (K (R u,0)) (K (R v,0))
  rw [hL,hL] at alg
  rw [F.powerCoeff_eq L hf orth]
  unfold pairCoeff volumeCoeff verticalCoeff powerPlot plot
  change P.orientation e O i (c x) * exteriorPower (m+1)
      ((val O (c.symm (c x))).compContinuousLinearMap K)
        (Fin.cons (R u,0) (Fin.cons (R v,0) (fun j => (0,e j)))) =
    P.orientation e O i (c x) * exteriorPower m
      ((val O (c.symm (c x))).compContinuousLinearMap K) (fun j => (0,e j)) *
        (((m:ℝ)+1) * val O x ![L x u,L x v])
  rw [c.left_inv hy',exteriorPower_comp,exteriorPower_comp,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,Fin.comp_cons,Fin.comp_cons]
  change _ * exteriorPower (m+1) (val O x) (Fin.cons (K (R u,0)) (Fin.cons (K (R v,0)) w)) =
    _ * exteriorPower m (val O x) w * _
  rw [alg,mul_comm (((m:ℝ)+1) * val O x ![L x u,L x v]),mul_assoc]

/-- The normalized pushforward on the base is the fiber integral with
the two horizontal arguments inserted before all vertical arguments. -/
theorem raw_eq_slice (u v : B) :
    val (A.raw O) s ![u,v] = F.powerPush L u v / ((m:ℝ)+1) := by
  have ho := A.orients s
  rw [A.raw_apply ho.1]
  unfold fiberPair FiberSlice.powerPush
  exact congrArg (fun t : ℝ => t / ((m:ℝ)+1))
    (fiberIntegral_slice F hf (A.mem s) (ho.pair_regular ho.1 _ _)
      _ (slice_pair A F hf L hr orth u v)).2

theorem corrected_eq_slice (ζ : Subfibrations.TwoForm B S) (u v : B) :
    val (A.corrected O ζ) s ![u,v] =
      F.powerPush L u v / ((m:ℝ)+1) - F.volume * val ζ s ![u,v] := by
  change val (A.raw O) s ![u,v] - A.volume O s * val ζ s ![u,v] = _
  rw [A.volume_eq_slice F hf,A.raw_eq_slice F hf L hr orth]

theorem mean_eq_slice (u v : B) :
    val (A.meanForm O) s ![u,v] = (((m:ℝ)+1) * F.volume)⁻¹ * F.powerPush L u v := by
  change (A.volume O s)⁻¹ * val (A.raw O) s ![u,v] = _
  rw [A.volume_eq_slice F hf,A.raw_eq_slice F hf L hr orth,mul_inv_rev,
    mul_assoc,div_eq_inv_mul]

/-- The normalized correction of Remark 6.15 recovers the correction
in the minimal-coupling identity for a mean-zero comoment map. -/
theorem mean_eq_correction {M : X → Coupling.TwoForm B} {ζ : Subfibrations.TwoForm B S}
    (mean : F.MeanZero M)
    (he : ∀ x u v, val O x ![L x u,L x v] + M x ![u,v] = val ζ (f x) ![u,v]) :
    A.meanForm O s = ζ s := by
  apply two_ext (A := B)
  intro u v
  exact (A.mean_eq_slice F hf L hr orth u v).trans (F.correction L hf orth mean he u v).2.symm

end NonlinearBKNMorphism.Bochner.FiberAtlas

