import ComplexFiberBundle.Geometry.HodgeVariation.VerticalProduct
import ComplexFiberBundle.Geometry.GaugeTheory.HitchinFixedGaugeSlice
noncomputable section
open Set Filter
open scoped Topology ContDiff
open NonlinearHodge.PaperGeometry.HitchinSlice
namespace ComplexFiberBundle.Geometry.HodgeVariation.VerticalSlice
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {B G E Y : Type}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

variable (D : HilbertDeformation (𝕜 := ℂ) G E Y) (C : B →L[ℂ] Y)

variable {A H K : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℂ K]
    (M : B → DolbeaultGaugeModel A H K Y) (φ : K)
    (e : E ≃L[ℂ] H × K) (grp : G → Aˣ)


/-- Local parameter dependence in the bounded Dolbeault model. These
are conditions on operators before imposing any solution equation. -/
structure HolomorphicOperators (M : B → DolbeaultGaugeModel A H K Y) : Prop where
  connectionLeft : ContDiffAt ℂ 1 (fun b => (M b).connection.left) 0
  connectionRight : ContDiffAt ℂ 1 (fun b => (M b).connection.right) 0
  higgsLeft : ContDiffAt ℂ 1 (fun b => (M b).higgs.left) 0
  higgsRight : ContDiffAt ℂ 1 (fun b => (M b).higgs.right) 0
  derivativeZero : ContDiffAt ℂ 1 (fun b => (M b).dbarZero) 0
  derivative : ContDiffAt ℂ 1 (fun b => (M b).dbar) 0
  mixedBracket : ContDiffAt ℂ 1 (fun b => (M b).bracket) 0

def relation (x : B × E) : Y := (M x.1).Equation φ e x.2

def gauge (p : G × (B × E)) : E := (M p.2.1).actInCoordinates φ e (grp p.1) p.2.2

omit [CompleteSpace B] [CompleteSpace E] [CompleteSpace A] [CompleteSpace Y] in
theorem relation_smooth (h : HolomorphicOperators M) :
    ContDiffAt ℂ 1 (relation M φ e) 0 := by
  have hs : ContDiffAt ℂ 1 (fun p : B × E => e p.2) 0 :=
    e.contDiff.contDiffAt.comp _ contDiffAt_snd
  have ht : ContDiffAt ℂ 1 (fun p : B × E => φ + (e p.2).2) 0 :=
    contDiffAt_const.add hs.snd
  exact ((h.derivative.comp (f := Prod.fst) 0 contDiffAt_fst).clm_apply ht).add
    (((h.mixedBracket.comp (f := Prod.fst) 0 contDiffAt_fst).clm_apply ht).clm_apply hs.fst)

omit [CompleteSpace B] [CompleteSpace E] [CompleteSpace G] [CompleteSpace Y] in
theorem gauge_smooth (h : HolomorphicOperators M)
    (hd : ContDiffAt ℂ 1 (fun g => (grp g : A)) 0) :
    ContDiffAt ℂ 1 (gauge M φ e grp) 0 := by
  let b : G × (B × E) → B := fun p => p.2.1
  have hb : ContDiffAt ℂ 1 b 0 := contDiffAt_snd.fst
  have hg : ContDiffAt ℂ 1 (fun p : G × (B × E) => (grp p.1 : A)) 0 :=
    by
      have hd' := hd.comp (f := Prod.fst) (0 : G × (B × E)) contDiffAt_fst
      exact hd'
  have hi : ContDiffAt ℂ 1 (fun p : G × (B × E) => ((grp p.1)⁻¹ : Aˣ).val) 0 := by
    have h' := (contDiffAt_ringInverse (𝕜 := ℂ) (n := 1) (grp 0)).comp
      (f := fun p : G × (B × E) => (grp p.1 : A)) 0 hg
    simpa only [Function.comp_def,Ring.inverse_unit] using h'
  have he : ContDiffAt ℂ 1 (fun p : G × (B × E) => e p.2.2) 0 :=
    e.contDiff.contDiffAt.comp _ contDiffAt_snd.snd
  have ha := ((h.connectionRight.comp 0 hb).clm_apply hi)
  have hc := ha.clm_apply (((h.connectionLeft.comp 0 hb).clm_apply hg).clm_apply he.fst)
  have hr := ha.clm_apply ((h.derivativeZero.comp 0 hb).clm_apply hg)
  have hk := ((h.higgsRight.comp 0 hb).clm_apply hi).clm_apply
    (((h.higgsLeft.comp 0 hb).clm_apply hg).clm_apply ((contDiffAt_const (c := φ)).add he.snd))
  exact e.symm.contDiff.contDiffAt.comp _ ((hc.sub
    ((contDiffAt_const (c := (2 * Complex.I))).smul hr)).prodMk
      (hk.sub (contDiffAt_const (c := φ))))

end ComplexFiberBundle.Geometry.HodgeVariation.VerticalSlice
