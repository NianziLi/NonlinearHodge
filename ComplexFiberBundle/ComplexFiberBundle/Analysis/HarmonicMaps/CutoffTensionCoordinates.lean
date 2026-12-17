import ComplexFiberBundle.Analysis.HarmonicMaps.CutoffPotentials

/-!
Li–Sheng, §5, proof of Proposition 5.27. The source divergence term is
written in the density coordinates of EquivariantDensityVariation.
The target connection is given by the ordinary Christoffel formula for N
and by the projected Mabuchi symbol −1/2 grad(u)·grad(v) for H₀.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold Classical
open NzLean.NonlinearHarmonicMetrics.ImmersionSecondFormNormality

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet.Cutoff

variable {d n m : ℕ}
  {S : Type*} [TopologicalSpace S] [MeasurableSpace S] {σ : Measure S}
  {N : Type*} [TopologicalSpace N] [MeasurableSpace N] {ν : Measure N}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Cn m) Y]
  [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure Y} [IsFiniteMeasure μ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (A : MetricAtlas d σ) (B : MetricAtlas n ν)

/-- The first-order correction in the coordinate Laplace–Beltrami operator. -/
def drift (i : S) (a b : Fin d) (z : Rn d) : ℝ :=
  (A.rho i z)⁻¹ * dd (fun w => A.rho i w * A.g i w a b) (axis a) z

lemma driftSmooth (i : S) {z : Rn d} (hz : z ∈ (A.c i).target) (a b : Fin d) :
    ContDiffAt ℝ ∞ (drift A i a b) z := by
  have hr := A.rho_smooth i z hz
  exact (hr.inv (A.rho_pos i z hz).ne').mul
    (ddSmooth (hr.mul (A.smooth i z hz a b)) (axis a))

/-- The covariant metric is the inverse of the contravariant matrix furnished
by MetricAtlas. -/
def metricEntry (p : N) (r s : Fin n) (z : Rn n) : ℝ :=
  cramerVal (Matrix.of (B.g p z)) (fun k => if k = s then 1 else 0) r

lemma metricEntrySmooth (p : N) {z : Rn n} (hz : z ∈ (B.c p).target)
    (r s : Fin n) : ContDiffAt ℝ ∞ (metricEntry B p r s) z := by
  have hn : (Matrix.of (B.g p z)).det ≠ 0 := by
    intro e
    have h := B.volumeDensity p z hz
    rw [e,mul_zero] at h
    exact zero_ne_one h
  exact cramerSmooth (M := fun t => Matrix.of (B.g p t))
    (v := fun _ k => if k = s then 1 else 0) r (B.smooth p z hz)
    (fun _ => contDiffAt_const) hn

def metricN (p : N) (z u v : Rn n) : ℝ :=
  ∑ r, ∑ s, metricEntry B p r s z * u r * v s

def christoffel (p : N) (r a b : Fin n) (z : Rn n) : ℝ :=
  ∑ k, B.g p z r k *
    ((dd (metricEntry B p b k) (axis a) z + dd (metricEntry B p a k) (axis b) z -
      dd (metricEntry B p a b) (axis k) z) * (2 : ℝ)⁻¹)

lemma christoffelSmooth (p : N) {z : Rn n} (hz : z ∈ (B.c p).target)
    (r a b : Fin n) : ContDiffAt ℝ ∞ (christoffel B p r a b) z := by
  unfold christoffel
  apply sumSmooth
  intro k _
  have h := metricEntrySmooth B p hz
  exact (B.smooth p z hz r k).mul
    ((((ddSmooth (h b k) (axis a)).add (ddSmooth (h a k) (axis b))).sub
      (ddSmooth (h a b) (axis k))).mul contDiffAt_const)

/-- Trace of the covariant Hessian in a target coordinate chart. -/
def tensionN (i : S) (p : N) (u : Rn d → Rn n) (z : Rn d) : Rn n :=
  fun r => ∑ a, ∑ b,
    (A.g i z a b * (dd (dd (fun w => u w r) (axis b)) (axis a) z +
      ∑ k, ∑ l, christoffel B p r k l (u z) *
        dd (fun w => u w k) (axis a) z * dd (fun w => u w l) (axis b) z) +
     drift A i a b z * dd (fun w => u w r) (axis b) z)

lemma tensionNSmooth (i : S) (p : N) {u : Rn d → Rn n} {z : Rn d}
    (hz : z ∈ (A.c i).target) (hu : ContDiffAt ℝ ∞ u z)
    (hp : u z ∈ (B.c p).target) : ContDiffAt ℝ ∞ (tensionN A B i p u) z := by
  have hc (r : Fin n) : ContDiffAt ℝ ∞ (fun w => u w r) z :=
    (contDiffAt_pi.mp hu) r
  apply contDiffAt_pi.mpr
  intro r
  unfold tensionN
  apply sumSmooth
  intro a _
  apply sumSmooth
  intro b _
  apply ContDiffAt.add _ ((driftSmooth A i hz a b).mul (ddSmooth (hc r) (axis b)))
  apply ContDiffAt.mul (A.smooth i z hz a b)
  apply ContDiffAt.add (ddSmooth (ddSmooth (hc r) (axis b)) (axis a))
  apply sumSmooth
  intro k _
  apply sumSmooth
  intro l _
  exact (((christoffelSmooth B p hp r k l).comp z hu).mul
    (ddSmooth (hc k) (axis a))).mul (ddSmooth (hc l) (axis b))

variable (K : KahlerData m Y μ)

/-- The metric contraction of the two fiber differentials in a fixed
holomorphic chart. -/
def localContraction (u v w : E → Y → ℝ) (p : Y) (s : E) (z : Cn m) : ℝ :=
  ∑ k : Fin m × Bool, dd (leaf p (v s)) (realAxis k) z *
    cramerVal (fiberMatrix K p (u s) z)
      (fun j => dd (leaf p (w s)) (realAxis j) z) k

lemma localContractionSmooth {u v w : E → Y → ℝ} {x : E}
    (hu : FiberSmooth K u x) (hv : FiberSmooth K v x) (hw : FiberSmooth K w x)
    (hp : positivePot K (u x)) (p : Y) (hi : p ∈ windows K)
    (z : Cn m) (hz : z ∈ box K p) :
    ContDiffAt ℝ ∞ (Function.uncurry (localContraction K u v w p)) (x,z) := by
  have h := boxInside K p hz
  change ContDiffAt ℝ ∞ (fun r : E × Cn m => localContraction K u v w p r.1 r.2) (x,z)
  unfold localContraction
  apply sumSmooth
  intro k _
  apply ContDiffAt.mul (rightD (hv p z h) (realAxis k))
  exact cramerSmooth (M := fun r : E × Cn m => fiberMatrix K p (u r.1) r.2)
    (v := fun r j => dd (leaf p (w r.1)) (realAxis j) r.2) k
    (fiberMatrixSmooth K hu p z h) (fun j => rightD (hw p z h) (realAxis j))
    (positiveDet (hp p hi z hz)).ne'

/-- The fiber gradient pairing is assembled with the normalized squares of
compact chart bumps. In each chart the contraction uses the inverse of the
actual Kähler metric of the varying potential. -/
def mabuchiSymbol (u v w : E → Y → ℝ) (s : E) (y : Y) : ℝ :=
  (-(2 : ℝ)⁻¹) * (blend K (localContraction K u v w) s y /
    blend K (fun _ _ _ => 1) s y)

lemma mabuchiSymbolSmooth (hY : ComplexCharts m Y) {u v w : E → Y → ℝ} {x : E}
    (hu : FiberSmooth K u x) (hv : FiberSmooth K v x) (hw : FiberSmooth K w x)
    (hp : positivePot K (u x)) : FiberSmooth K (mabuchiSymbol K u v w) x := by
  have hn := blendSmooth K hY (f := localContraction K u v w)
    (x := x) (localContractionSmooth K hu hv hw hp)
  have hd := blendSmooth K hY (f := fun _ (_ : E) _ => 1) (x := x)
    (fun _ _ _ _ => contDiffAt_const)
  intro p z hz
  exact contDiffAt_const.mul ((hn p z hz).div (hd p z hz)
    (weightPos K x ((chartAt (Cn m) p).symm z)).ne')

def rawTrace (i : S) (u : Rn d → Y → ℝ) (z : Rn d) (y : Y) : ℝ :=
  ∑ a, ∑ b, (A.g i z a b *
    (spatialD (spatialD u (axis b)) (axis a) z y +
     mabuchiSymbol K u (spatialD u (axis a)) (spatialD u (axis b)) z y) +
    drift A i a b z * spatialD u (axis b) z y)

/-- The tangent projection in the affine potential chart removes the
fiberwise additive constant after taking the trace. -/
def tensionPot (o : Y) (i : S) (u : Rn d → Y → ℝ) (z : Rn d) (y : Y) : ℝ :=
  rawTrace A K i u z y - rawTrace A K i u z o

theorem tensionPotSmooth (hY : ComplexCharts m Y) (o : Y) (i : S)
    {u : Rn d → Y → ℝ} {z : Rn d} (hz : z ∈ (A.c i).target)
    (hu : FiberSmooth K u z) (hp : positivePot K (u z)) :
    FiberSmooth K (tensionPot A K o i u) z := by
  have hraw : FiberSmooth K (rawTrace A K i u) z := by
    intro p w hw
    change ContDiffAt ℝ ∞ (fun r : Rn d × Cn m =>
      rawTrace A K i u r.1 ((chartAt (Cn m) p).symm r.2)) (z,w)
    unfold rawTrace
    apply sumSmooth
    intro a _
    apply sumSmooth
    intro b _
    have ha := hu.spatial (axis a)
    have hb := hu.spatial (axis b)
    have hs := mabuchiSymbolSmooth K hY hu ha hb hp
    exact (((A.smooth i z hz a b).comp (z,w) contDiffAt_fst).mul
      (((hb.spatial (axis a)) p w hw).add (hs p w hw))).add
        (((driftSmooth A i hz a b).comp (z,w) contDiffAt_fst).mul (hb p w hw))
  intro p w hw
  have ho : ContDiffAt ℝ ∞
      ((fun s => rawTrace A K i u s o) ∘ (Prod.fst : Rn d × Cn m → Rn d)) (z,w) :=
    (hraw.eval o).comp (z,w) contDiffAt_fst
  exact (hraw p w hw).sub ho

/-- The time-dependent expressions in the two target charts. -/
def moveN (i : S) (p : N) (u : Rn d → Rn n) (χ : S → ℝ) (r : ℝ × Rn d) : Rn n :=
  u r.2 + r.1 • (χ ((A.c i).symm r.2) • tensionN A B i p u r.2)

def movePot (o : Y) (i : S) (u : Rn d → Y → ℝ) (χ : S → ℝ)
    (r : ℝ × Rn d) (y : Y) : ℝ :=
  u r.2 y + r.1 * (χ ((A.c i).symm r.2) * tensionPot A K o i u r.2 y)

lemma moveNSmooth (i : S) (p : N) {u : Rn d → Rn n} {χ : S → ℝ}
    {z : Rn d} (hz : z ∈ (A.c i).target) (hu : ContDiffAt ℝ ∞ u z)
    (hp : u z ∈ (B.c p).target) (hc : ContDiffAt ℝ ∞ (χ ∘ (A.c i).symm) z)
    (t : ℝ) : ContDiffAt ℝ ∞ (moveN A B i p u χ) (t,z) := by
  have ht := tensionNSmooth A B i p hz hu hp
  have hχ : ContDiffAt ℝ ∞
      ((χ ∘ (A.c i).symm) ∘ (Prod.snd : ℝ × Rn d → Rn d)) (t,z) :=
    hc.comp (t,z) contDiffAt_snd
  exact (hu.comp (t,z) contDiffAt_snd).add
    (contDiffAt_fst.smul (hχ.smul (ht.comp (t,z) contDiffAt_snd)))

lemma movePotSmooth (hY : ComplexCharts m Y) (o : Y) (i : S)
    {u : Rn d → Y → ℝ} {χ : S → ℝ} {z : Rn d} (hz : z ∈ (A.c i).target)
    (hu : FiberSmooth K u z) (hp : positivePot K (u z))
    (hc : ContDiffAt ℝ ∞ (χ ∘ (A.c i).symm) z) (t : ℝ) :
    FiberSmooth K (movePot A K o i u χ) (t,z) := by
  have ht := tensionPotSmooth A K hY o i hz hu hp
  have hu' : FiberSmooth K (fun r : ℝ × Rn d => u r.2) (t,z) :=
    FiberSmooth.precomp (g := Prod.snd) hu contDiffAt_snd
  have ht' : FiberSmooth K (fun r : ℝ × Rn d => tensionPot A K o i u r.2) (t,z) :=
    FiberSmooth.precomp (g := Prod.snd) ht contDiffAt_snd
  intro p w hw
  have htime : ContDiffAt ℝ ∞ (fun r : (ℝ × Rn d) × Cn m => r.1.1) ((t,z),w) :=
    contDiffAt_fst.comp _ contDiffAt_fst
  have hcut : ContDiffAt ℝ ∞
      ((χ ∘ (A.c i).symm) ∘ (Prod.snd ∘ Prod.fst)) ((t,z),w) :=
    hc.comp ((t,z),w) (contDiffAt_snd.comp ((t,z),w) contDiffAt_fst)
  exact (hu' p w hw).add (htime.mul (hcut.mul (ht' p w hw)))

lemma moveNFixed (i : S) (p : N) (u : Rn d → Rn n) (χ : S → ℝ)
    (t : ℝ) (z : Rn d) (h : t = 0 ∨ χ ((A.c i).symm z) = 0) :
    moveN A B i p u χ (t,z) = u z := by
  rcases h with h|h <;> simp [moveN,h]

lemma movePotFixed (o : Y) (i : S) (u : Rn d → Y → ℝ) (χ : S → ℝ)
    (t : ℝ) (z : Rn d) (h : t = 0 ∨ χ ((A.c i).symm z) = 0) :
    movePot A K o i u χ (t,z) = u z := by
  funext y
  rcases h with h|h <;> simp [movePot,h]

end ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet.Cutoff
end
