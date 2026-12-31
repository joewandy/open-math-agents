# Additional review of the numerical evidence

The first G39 reader accepted the homogeneous argument conditional on the G35 cover and had no table to recompute the signed coefficient. The missing evidence is now explicit. The primary .332 theorem did not require it.

## Material supplied and verification boundary

An AI reader checked the original tables and the stated deductions. The [reproduction guide](../../g41/REPRODUCE.md) explains the calculations in this edition.

The reader upheld the .560 continuous cover, the .5596 homogeneous rule and the signed example **in the model**, and found the G35 numerical claims supported conditional on their paper inputs. The following is the director's report of the reader's specific checks and cautions.

* For the third window the recursion checks 108 intervals in 17562 nodes. The real cover uses upward upper endpoints, overlapping closed children, decreasing order, and the switching rule at the **actual** capacity. The ninth slot is at most $.560/11<.059268$. The least unscaled $W_0$ is $.18687035294\ldots$, above $.187(1399/1400)$ by more than .00000392. On return $\xi\le.559606,\ \beta\le.559607,\ 2\beta-d\le.923214,\ 2\beta+3d\le1.886218,\ 624\beta+551d\le490.067836$.
* For $(7,12,14,32)$, [the table](../../g23/weighted/w1900.json) gives $10^6-990663-500000-375000+490663+365663=-9337$. The reflected simplex has volume $1/6$ in the first three bin offsets. Jensen gives mass at least $74696/33693609375$ at total one. The ideal decrease per unit is $33000/773647$. This gives a decrease above $9.4\cdot10^{-8}$ in the model on this one profile. At .5596 the rounded rate with the same allowances is below 3.575. The .560 rounded price of 3.572 would be too low. The main numerical bound uses just the old assignment, so this effect is not counted in it.
* The [direct checker](../../g35/audit.py) validates all raised cells by interval unions, recomputes fallback levels, and uses the G23 directed integrator. Use the actual printed upper 3.261917688274195170. The final assertion alone is weaker. Compare the old lower 3.263488723836966526 in the separate [G23 output](../../g23/weightedmu/checked.txt). The [negative profiles](../../g23/weightednu/checked.txt) include both boundary faces. Downward Jensen rounding gives eligible mass at least .038778067151655046, above .03877 even after subtracting $43\cdot10^{-10}+10^{-10}$. Again use the directed output of switch_mass.py. The total is below .0424. The resulting upper 3.41401504, scale and margin agree.
