import Init

/-!
# Climate science, core

Textbook rules for the first gap problems, in Lean core only.
Every proof is complete.
-/

namespace ClimateScience.Core

/-! ## Problem 1: Planetary energy balance temperature

Rule: a planet absorbs solar flux `S * (1 - albedo)` over its disc and
re-radiates over its whole sphere, area 4 times the disc. Balance needs
absorbed flux per unit surface = `S * (1 - albedo) / 4`.
We work in whole percent for albedo and whole W/m^2 for the solar
constant, so the numerator `S * (100 - albedoPct)` is exact in Nat.
-/

/-- Solar constant in W/m^2, rounded textbook value. -/
def solarConstant : Nat := 1360

/-- Absorbed flux numerator: `solarConstant * (100 - albedoPct)`.
Divide by 100 for the albedo fraction and by 4 for the sphere. -/
def absorbedNumerator (albedoPct : Nat) : Nat :=
  solarConstant * (100 - albedoPct)

/-- Earth albedo is about 30 percent. -/
def earthAlbedoPct : Nat := 30

theorem absorbed_earth : absorbedNumerator earthAlbedoPct = 95200 := by
  rfl

theorem absorbed_no_albedo : absorbedNumerator 0 = 136000 := by
  rfl

theorem absorbed_full_albedo : absorbedNumerator 100 = 0 := by
  rfl

/-- Higher albedo never increases absorbed flux, for albedo at most 100. -/
theorem absorbed_mono {a b : Nat} (ha : a ≤ 100) (hb : b ≤ 100) (h : a ≤ b) :
    absorbedNumerator b ≤ absorbedNumerator a := by
  unfold absorbedNumerator solarConstant
  omega

/-- Balance check in numerator units: absorbed equals outgoing. -/
def isBalanced (albedoPct outgoingNumerator : Nat) : Prop :=
  absorbedNumerator albedoPct = outgoingNumerator

theorem earth_balanced : isBalanced earthAlbedoPct 95200 := by
  unfold isBalanced
  exact absorbed_earth

/-! ## Problem 2: Greenhouse gas absorption bands

Rule: greenhouse gases absorb infrared in specific bands and are
transparent in the atmospheric window (about 8 to 12 micrometres).
Carbon dioxide absorbs strongly near 15 micrometres, methane near
7.7 micrometres (modelled here by the 8 band edge as absorbing for
water vapour and not for carbon dioxide in the window).
Bands are modelled as whole micrometre labels 8, 12, and 15.
-/

inductive GreenhouseGas where
  | carbonDioxide | methane | waterVapour
  deriving DecidableEq, Repr

/-- Does the gas absorb infrared at this wavelength (micrometres)? -/
def absorbsAt : GreenhouseGas → Nat → Bool
  | .carbonDioxide, 15 => true
  | .carbonDioxide, _ => false
  | .methane, 8 => true
  | .methane, _ => false
  | .waterVapour, 8 => true
  | .waterVapour, 12 => true
  | .waterVapour, 15 => true
  | .waterVapour, _ => false

theorem co2_absorbs_15 : absorbsAt .carbonDioxide 15 = true := by rfl

theorem co2_window_transparent : absorbsAt .carbonDioxide 12 = false := by rfl

theorem co2_window8_transparent : absorbsAt .carbonDioxide 8 = false := by rfl

theorem methane_absorbs_8 : absorbsAt .methane 8 = true := by rfl

theorem methane_not_15 : absorbsAt .methane 15 = false := by rfl

theorem water_absorbs_12 : absorbsAt .waterVapour 12 = true := by rfl

/-- Number of the three sampled bands a gas absorbs in. -/
def absorbedBandCount (g : GreenhouseGas) : Nat :=
  [8, 12, 15].filter (fun w => absorbsAt g w) |>.length

theorem co2_band_count : absorbedBandCount .carbonDioxide = 1 := by rfl

theorem water_band_count : absorbedBandCount .waterVapour = 3 := by rfl

/-! ## Problem 3: Albedo feedback sign

Rule: a rise in albedo reflects more sunlight, so absorbed flux falls
and the surface cools: the plain albedo feedback is damping
(negative). The ice albedo loop is the opposite case: warming melts
ice, albedo falls, absorption rises, so that loop is amplifying.
Signs are +1 for amplifying and -1 for damping, as in Floor.
-/

inductive FeedbackKind where
  | albedoIncrease | iceMelt
  deriving DecidableEq, Repr

/-- Sign factor of each feedback: -1 damping, +1 amplifying. -/
def feedbackFactor : FeedbackKind → Int
  | .albedoIncrease => -1
  | .iceMelt => 1

theorem albedo_feedback_damping : feedbackFactor .albedoIncrease = -1 := by rfl

theorem ice_feedback_amplifying : feedbackFactor .iceMelt = 1 := by rfl

/-- Temperature contribution of a feedback: factor times magnitude. -/
def feedbackEffect (k : FeedbackKind) (magnitude : Int) : Int :=
  feedbackFactor k * magnitude

theorem albedo_effect_cools (m : Int) (hm : 0 < m) :
    feedbackEffect .albedoIncrease m < 0 := by
  show (-1 : Int) * m < 0
  omega

theorem ice_effect_warms (m : Int) (hm : 0 < m) :
    0 < feedbackEffect .iceMelt m := by
  show (0 : Int) < 1 * m
  omega

theorem albedo_effect_value : feedbackEffect .albedoIncrease 5 = -5 := by rfl

/-! ## Problem 4: Stefan-Boltzmann emission step

Rule: emitted flux is `sigma * T^4`. Doubling the absolute temperature
multiplies emission by `2^4 = 16`. We prove the fourth-power step in
Nat with sigma scaled to 1 unit, which isolates the T^4 law.
-/

/-- Emission in scaled units: `T^4`, written as `t * t * t * t`. -/
def emission (t : Nat) : Nat := t * t * t * t

theorem emission_one : emission 1 = 1 := by rfl

theorem emission_two : emission 2 = 16 := by rfl

theorem emission_doubling (t : Nat) : emission (2 * t) = 16 * emission t := by
  unfold emission
  have h : (2 * t) * (2 * t) * (2 * t) * (2 * t)
      = (2 * 2 * 2 * 2) * (t * t * t * t) := by ac_rfl
  rw [h]

/-! ## Problem 5: Radiative forcing from carbon dioxide doubling

Rule: the forcing from carbon dioxide is logarithmic in concentration,
`Delta F = 5.35 * ln(C / C0)` W/m^2. Each doubling of concentration
therefore adds the same forcing, `5.35 * ln 2`, about 3.7 W/m^2.
We record forcing in tenths of a W/m^2, so one doubling is 37 units,
and `n` doublings give `37 * n` units: equal steps per doubling is
exactly the recorded form of the logarithmic law.
-/

/-- Forcing from one doubling of carbon dioxide, in tenths of a W/m^2. -/
def co2DoublingForcingTenths : Nat := 37

/-- Forcing after `n` doublings, in tenths of a W/m^2. -/
def co2ForcingTenths (doublings : Nat) : Nat :=
  co2DoublingForcingTenths * doublings

theorem co2_forcing_no_doubling : co2ForcingTenths 0 = 0 := by rfl

theorem co2_forcing_one_doubling : co2ForcingTenths 1 = 37 := by rfl

theorem co2_forcing_two_doublings : co2ForcingTenths 2 = 74 := by rfl

/-- Each extra doubling adds the same forcing: the logarithmic step. -/
theorem co2_forcing_step (n : Nat) :
    co2ForcingTenths (n + 1) = co2ForcingTenths n + 37 := by
  unfold co2ForcingTenths co2DoublingForcingTenths
  omega

/-- Forcing from doublings is positive as soon as there is a doubling. -/
theorem co2_forcing_pos {n : Nat} (hn : 0 < n) : 0 < co2ForcingTenths n := by
  unfold co2ForcingTenths co2DoublingForcingTenths
  omega

/-- More doublings never give less forcing. -/
theorem co2_forcing_mono {a b : Nat} (h : a ≤ b) :
    co2ForcingTenths a ≤ co2ForcingTenths b := by
  unfold co2ForcingTenths co2DoublingForcingTenths
  omega

/-- Doubling from a doubled level adds the same step again:
forcing is a function of the ratio, not the starting level. -/
theorem co2_forcing_ratio_step (start : Nat) :
    co2ForcingTenths (start + 1) - co2ForcingTenths start = 37 := by
  rw [co2_forcing_step]
  omega

/-! ## Problem 6: Blackbody peak shift, Wien law

Rule: the wavelength where a blackbody emits most obeys Wien's law,
`peak wavelength * temperature = b`, with `b` about 2898
micrometre kelvin. Hotter bodies peak at shorter wavelengths.
We record the law in whole micrometres and whole kelvin with
`b = 2898`, so a peak pair is a pair whose product is 2898.
-/

/-- Wien constant in micrometre kelvin, rounded textbook value. -/
def wienConstant : Nat := 2898

/-- A wavelength (micrometres) is the peak for a temperature (kelvin)
when their product is the Wien constant. -/
def isWienPeak (wavelength temp : Nat) : Prop :=
  wavelength * temp = wienConstant

theorem wien_peak_2898K : isWienPeak 1 2898 := by
  unfold isWienPeak wienConstant
  rfl

theorem wien_peak_1449K : isWienPeak 2 1449 := by
  unfold isWienPeak wienConstant
  rfl

theorem wien_peak_966K : isWienPeak 3 966 := by
  unfold isWienPeak wienConstant
  rfl

/-- The recorded shift on textbook examples: doubling the temperature
from 1449 K to 2898 K halves the peak wavelength from 2 to 1. -/
theorem wien_shift_example : isWienPeak 2 1449 ∧ isWienPeak 1 2898 ∧ 1 < 2 := by
  exact ⟨wien_peak_1449K, wien_peak_2898K, by omega⟩

/-- General shift: of two Wien peaks, the hotter body peaks at the
strictly shorter wavelength. -/
theorem wien_hotter_shorter {l1 l2 t1 t2 : Nat}
    (h1 : isWienPeak l1 t1) (h2 : isWienPeak l2 t2)
    (hl1 : 0 < l1) (ht : t1 < t2) : l2 < l1 := by
  unfold isWienPeak wienConstant at h1 h2
  cases Nat.lt_or_ge l2 l1 with
  | inl h => exact h
  | inr hge =>
    exfalso
    have hle : l1 * t2 ≤ l2 * t2 := Nat.mul_le_mul_right t2 hge
    have hlt : l1 * t1 < l1 * t2 :=
      Nat.mul_lt_mul_of_pos_left ht hl1
    omega

/-! ## Problem 7: Solar insolation by latitude

Rule: the solar flux on a horizontal surface falls off with the
cosine of latitude: full at the equator, half at 60 degrees where
`cos 60 = 1/2`, and zero at the pole. We record insolation as a
percentage of the equatorial value at the textbook latitudes
0, 60, and 90 degrees.
-/

/-- Insolation at a latitude, as a percentage of the equatorial value,
recorded at the textbook latitudes 0, 60, and 90 degrees. -/
def insolationPct : Nat → Nat
  | 0 => 100
  | 60 => 50
  | 90 => 0
  | _ => 0

theorem insolation_equator : insolationPct 0 = 100 := by rfl

theorem insolation_sixty : insolationPct 60 = 50 := by rfl

theorem insolation_pole : insolationPct 90 = 0 := by rfl

/-- At 60 degrees the surface receives exactly half the equatorial flux. -/
theorem insolation_sixty_half : 2 * insolationPct 60 = insolationPct 0 := by rfl

/-- The equator receives strictly more than 60 degrees, which receives
strictly more than the pole: insolation falls with latitude. -/
theorem insolation_falls :
    insolationPct 90 < insolationPct 60 ∧ insolationPct 60 < insolationPct 0 := by
  exact ⟨by decide, by decide⟩

/-- No recorded latitude receives more than the equator. -/
theorem insolation_le_equator (lat : Nat) : insolationPct lat ≤ 100 := by
  unfold insolationPct
  split <;> omega

/-! ## Problem 8: Aerosol cooling sign

Rule: aerosols reflect sunlight back to space, so their direct
radiative forcing is negative: they cool. More aerosol loading gives
a larger cooling magnitude, and no aerosols give no forcing.
We record the forcing in tenths of a W/m^2 as a signed value,
`-loading`, for a loading measured in the same units.
-/

/-- Aerosol forcing in tenths of a W/m^2 for a given loading:
always the negative of the loading. -/
def aerosolForcingTenths (loading : Nat) : Int := -(loading : Int)

theorem aerosol_forcing_none : aerosolForcingTenths 0 = 0 := by
  unfold aerosolForcingTenths
  rfl

theorem aerosol_forcing_value : aerosolForcingTenths 5 = -5 := by
  unfold aerosolForcingTenths
  rfl

/-- Any positive aerosol loading cools: its forcing is negative. -/
theorem aerosol_cools {loading : Nat} (h : 0 < loading) :
    aerosolForcingTenths loading < 0 := by
  unfold aerosolForcingTenths
  omega

/-- More aerosol loading never warms: forcing is nonincreasing. -/
theorem aerosol_forcing_mono {a b : Nat} (h : a ≤ b) :
    aerosolForcingTenths b ≤ aerosolForcingTenths a := by
  unfold aerosolForcingTenths
  omega

/-- The cooling magnitude equals the loading. -/
theorem aerosol_magnitude (loading : Nat) :
    -aerosolForcingTenths loading = (loading : Int) := by
  unfold aerosolForcingTenths
  simp

end ClimateScience.Core
